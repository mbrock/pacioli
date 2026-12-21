{-# OPTIONS --safe #-}

module Pacioli.WriteLoop where

open import Data.List.Base using (List; []; _∷_; _++_; length; take; drop)
open import Data.List.Properties using (++-identityʳ; length-++; drop-drop; length-drop; drop-all)
open import Data.Nat.Base using (ℕ; suc; _+_; _⊓_; _≤_; _≤′_; ≤′-step; ≤′-refl; z≤n; s≤s)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (∃; _×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst; module ≡-Reasoning)
open import Pacioli.BufferTime
open import Pacioli.Custody
open import Pacioli.LinearBuffer
open import Pacioli.Settlement

-- A sink offers a budget on each successful call, possibly zero. The
-- loop keeps offering the remaining suffix. After completion it stutters.
module WriteLoop {A : Set} {capacity : ℕ}
  (source : LinearBuffer.Buffer A capacity) (budget : ℕ → ℕ) where
  open LinearBuffer A capacity
  open BufferTime A capacity
  open Custody A
  open Settlement A
  open ≡-Reasoning

  private
    accepted : Buffer → ℕ → ℕ
    accepted b i = budget i ⊓ length (unread b)

    within : ∀ b i → seek b + accepted b i ≤ length (storage b)
    within b i = ℕ.≤-trans (ℕ.+-monoʳ-≤ (seek b) (ℕ.m⊓n≤n (budget i) (length (unread b))))
      (ℕ.≤-reflexive (reclaimed b))

  state : ℕ → Buffer
  state 0 = source
  state (suc i) = consume (state i) (accepted (state i) i) (within (state i) i)

  step : ∀ i → Path (state i) (state (suc i))
  step i = get stay (accepted (state i) i) (within (state i) i)

  open Schedule state step public

  closed : ∀ i → Closed history i
  closed i _ = refl

  -- Between acknowledgements we have the original storage and an exact unpaid suffix.
  retained : ∀ i → storage (state i) ≡ storage source
  retained 0 = refl
  retained (suc i) = retained i

  sent : ℕ → List A
  sent j = delivered (observe (path (ℕ.z≤′n {j})))

  checkpoint : ∀ j → unread source ≡ sent j ++ unread (state j)
  checkpoint j rewrite observe-path (ℕ.z≤′n {j}) = remainder history (closed 0) (ℕ.z≤′n {j})

  cursor : ∀ j → seek (state j) ≡ seek source + length (sent j)
  cursor j = ℕ.+-cancelʳ-≡ (length rest) _ _ (begin
    seek (state j) + length rest                  ≡⟨ reclaimed (state j) ⟩
    length (storage (state j))                    ≡⟨ cong length (retained j) ⟩
    length (storage source)                       ≡⟨ sym (reclaimed source) ⟩
    seek source + length (unread source)          ≡⟨ cong (λ xs → seek source + length xs) (checkpoint j) ⟩
    seek source + length (sent j ++ rest)         ≡⟨ cong (seek source +_) (length-++ (sent j) {rest}) ⟩
    seek source + (length (sent j) + length rest) ≡⟨ sym (ℕ.+-assoc (seek source) (length (sent j)) (length rest)) ⟩
    (seek source + length (sent j)) + length rest ∎)
    where rest = unread (state j)

  -- No bound on consecutive zeros, and no promises needed after return.
  Fair : Set
  Fair = ∀ i → AtLeast 1 (unread (state i)) → ∃ λ j → i ≤′ j × 1 ≤ budget j

  private
    service : ∀ (xs : List A) n → 1 ≤ n → AtLeast 1 xs → AtLeast 1 (take (n ⊓ length xs) xs)
    service (_ ∷ _) (suc _) _ _ = s≤s z≤n

  responsive : Fair → Responsive history
  responsive fair i due with fair i due
  ... | j , p , ready = opportunity history p due (service (unread (state j)) (budget j) ready)

  private
    grant : ∀ {i j} (p : i ≤′ j) → AtLeast 1 (delivered (window history p)) →
      ∃ λ k → i ≤′ k × 1 ≤ budget k
    grant ≤′-refl ()
    grant (≤′-step {j} p) done with budget j in eq
    ... | 0 rewrite ++-identityʳ (delivered (window history p)) = grant p done
    ... | suc _ = j , p , subst (1 ≤_) (sym eq) (s≤s z≤n)

  fair : Responsive history → Fair
  fair live i due with live i due
  ... | j , p , done = grant p done

  finish : Fair → ∃ λ j → sent j ≡ unread source × unread (state j) ≡ []
  finish available with flush (responsive available) 0 (closed 0)
  ... | j , _ , _ , clear with checkpoint j
  ... | eq rewrite clear | ++-identityʳ (sent j) = j , sym eq , clear

  -- An independent test on the sink's offers alone, without running the loop.
  offered : ℕ → ℕ
  offered 0 = 0
  offered (suc i) = offered i + budget i

  private
    clamp : ∀ n (xs : List A) → drop (n ⊓ length xs) xs ≡ drop n xs
    clamp 0 xs = refl
    clamp (suc n) [] = refl
    clamp (suc n) (_ ∷ xs) = clamp n xs

  remaining : ∀ j → unread (state j) ≡ drop (offered j) (unread source)
  remaining 0 = refl
  remaining (suc i) = begin
    unread (state (suc i))                             ≡⟨ sym (drop-drop (seek b) (accepted b i) (storage b)) ⟩
    drop (accepted b i) (unread b)                     ≡⟨ clamp (budget i) (unread b) ⟩
    drop (budget i) (unread b)                         ≡⟨ cong (drop (budget i)) (remaining i) ⟩
    drop (budget i) (drop (offered i) (unread source)) ≡⟨ drop-drop (offered i) (budget i) (unread source) ⟩
    drop (offered (suc i)) (unread source)             ∎
    where b = state i

  covered : ∀ j → (length (unread source) ≤ offered j) ⇔ (unread (state j) ≡ [])
  covered j = mk⇔
    (λ enough → trans (remaining j) (drop-all (offered j) (unread source) enough))
    (λ clear → ℕ.m∸n≡0⇒m≤n (trans (sym (length-drop (offered j) (unread source)))
      (cong length (trans (sym (remaining j)) clear))))

  coverage : Fair ⇔ (∃ λ j → length (unread source) ≤ offered j)
  coverage = mk⇔
    (λ live → let j , _ , clear = finish live in j , Equivalence.from (covered j) clear)
    (λ { (j , enough) → fair (response {history}
      (drained history j (closed j) (Equivalence.to (covered j) enough))) })

module ShortWrites where
  open import Data.Char.Base using (Char)
  open import Data.String.Base using (toList)
  open LinearBuffer Char 4

  budget : ℕ → ℕ
  budget 1 = 2
  budget 3 = 8
  budget _ = 0

  module Loop = WriteLoop FourSlots.full budget
  open Loop

  available : Fair
  available = Equivalence.from coverage (4 , s≤s (s≤s (s≤s (s≤s z≤n))))

  paused : sent 3 ≡ toList "ab" × unread (state 3) ≡ toList "cd"
  paused = refl , refl

  done : sent 4 ≡ toList "abcd" × unread (state 4) ≡ [] × storage (state 4) ≡ toList "abcd"
  done = refl , refl , refl
