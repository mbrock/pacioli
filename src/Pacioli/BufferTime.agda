{-# OPTIONS --safe #-}

module Pacioli.BufferTime where

open import Data.List.Base using (List; []; length)
open import Data.List.Properties using (length-++)
open import Data.Nat.Base using (ℕ; suc; _+_; _∸_; _≤_; _≤′_; ≤′-refl; ≤′-step; z≤n; s≤s)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (∃; _×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; module ≡-Reasoning)
open import Pacioli.Core using (_//_)
open import Pacioli.Custody
open import Pacioli.LinearBuffer
open import Pacioli.Settlement
open import Pacioli.Solvency using (module Solvency)

module BufferTime (A : Set) (capacity : ℕ) where
  open LinearBuffer A capacity
  open Custody A
  open Settlement A
  open Solvency using (Profile; _▷_; Runs; need)
  open ≡-Reasoning

  private variable a b c : Buffer

  -- The resource is contiguous space at the end. A read does not give
  -- it back. A compaction does, even though custody sees an idle step.
  free : Buffer → ℕ
  free b = capacity ∸ length (storage b)

  space : Path a b → Profile
  space stay = 0 // 0
  space (put p xs _) = space p ▷ (0 // length xs)
  space (get p _ _) = space p
  space (compact {b} p) = space p ▷ (seek b // 0)

  space-join : (p : Path a b) (q : Path b c) → space (join p q) ≡ space p ▷ space q
  space-join p stay = sym (Solvency.▷-identityʳ (space p))
  space-join p (put q xs room) rewrite space-join p q = Solvency.▷-assoc (space p) (space q) (0 // length xs)
  space-join p (get q n ok) = space-join p q
  space-join p (compact {b} q) rewrite space-join p q = Solvency.▷-assoc (space p) (space q) (seek b // 0)

  private
    total : ∀ b → length (storage b) + free b ≡ capacity
    total b = ℕ.m+[n∸m]≡n (bounded b)

    spend : ∀ b c n → length (storage b) + n ≡ length (storage c) → free b ≡ n + free c
    spend b c n eq = ℕ.+-cancelˡ-≡ (length (storage b)) _ _ (begin
      length (storage b) + free b       ≡⟨ total b ⟩
      capacity                          ≡⟨ sym (total c) ⟩
      length (storage c) + free c       ≡⟨ cong (_+ free c) (sym eq) ⟩
      (length (storage b) + n) + free c ≡⟨ ℕ.+-assoc (length (storage b)) n (free c) ⟩
      length (storage b) + (n + free c) ∎)

  solvent : (p : Path a b) → Runs (space p) (free a) (free b)
  solvent stay = _ , refl , refl
  solvent (put {b} p xs room) = Solvency.join (space p) (0 // length xs)
    (free b , solvent p , free next , spend b next (length xs) (sym (length-++ (storage b) {xs})) , refl)
    where next = append b xs room
  solvent (get p n ok) = solvent p
  solvent (compact {b} p) = Solvency.join (space p) (seek b // 0)
    (free b , solvent p , free b , refl , spend (rebase b) b (seek b)
      (trans (ℕ.+-comm _ (seek b)) (reclaimed b)))

  -- At the earlier cut, exactly how much room would cover the path
  -- and still leave a valid append at the later cut?
  fits-after : (p : Path a b) (xs : List A) → (need (space p) (length xs) ≤ free a) ⇔ Fits b xs
  fits-after {a} {b} p xs = mk⇔ forward backward
    where
    forward : need (space p) (length xs) ≤ free a → Fits b xs
    forward ok with Solvency.sufficient (space p) (length xs) ok
    ... | _ , step , enough = ℕ.≤-trans (ℕ.+-monoʳ-≤ (length (storage b))
      (ℕ.≤-trans enough (ℕ.≤-reflexive (Solvency.deterministic (space p) step (solvent p)))))
      (ℕ.≤-reflexive (total b))

    backward : Fits b xs → need (space p) (length xs) ≤ free a
    backward fits = Solvency.necessary (space p) (solvent p)
      (ℕ.+-cancelˡ-≤ (length (storage b)) _ _ (ℕ.≤-trans fits (ℕ.≤-reflexive (sym (total b)))))

  -- Every slot is free, unread, or in the consumed prefix.
  private
    partition : ∀ b → (free b + length (unread b)) + seek b ≡ capacity
    partition b = begin
      (free b + length (unread b)) + seek b ≡⟨ ℕ.+-assoc (free b) (length (unread b)) (seek b) ⟩
      free b + (length (unread b) + seek b) ≡⟨ cong (free b +_) (ℕ.+-comm (length (unread b)) (seek b)) ⟩
      free b + (seek b + length (unread b)) ≡⟨ cong (free b +_) (reclaimed b) ⟩
      free b + length (storage b)           ≡⟨ ℕ.+-comm (free b) (length (storage b)) ⟩
      length (storage b) + free b           ≡⟨ total b ⟩
      capacity                              ∎

  reconcile : (p : Path a b) → (space p P.∙ᵀ post (observe p)) P.≈ᵀ (seek a // seek b)
  reconcile {a} {b} p = P.≈ᵀ-trans
    {space p P.∙ᵀ post (observe p)}
    {(free b // free a) P.∙ᵀ (length (unread b) // length (unread a))} {seek a // seek b}
    (P.∙ᵀ-cong {space p} {free b // free a} {post (observe p)} {length (unread b) // length (unread a)}
      (Solvency.balance (space p) (solvent p)) (balance (observe p)))
    (trans (partition b) (sym (trans (ℕ.+-comm (seek a) _) (partition a))))

  module Schedule (state : ℕ → Buffer) (step : ∀ i → Path (state i) (state (suc i))) where
    history : Run
    history = run (λ i → unread (state i)) (λ i → observe (step i))

    path : ∀ {i j} → i ≤′ j → Path (state i) (state j)
    path ≤′-refl = stay
    path (≤′-step p) = join (path p) (step _)

    observe-path : ∀ {i j} (p : i ≤′ j) → observe (path p) ≡ window history p
    observe-path ≤′-refl = refl
    observe-path (≤′-step p) = trans (observe-join (path p) (step _))
      (cong (_then observe (step _)) (observe-path p))

    flush : Responsive history → ∀ i → Closed history i → ∃ λ j → ∃ λ (p : i ≤′ j) →
      delivered (observe (path p)) ≡ unread (state i) × unread (state j) ≡ []
    flush live i closed with drain {history} (settlement {history} live) i closed
    ... | j , p , paid , empty′ = j , p , trans (cong delivered (observe-path p)) paid , empty′

module Shifts where
  open import Data.Char.Base using (Char)
  open import Data.String.Base using (toList)
  open import Relation.Nullary.Negation.Core using (¬_)
  open LinearBuffer Char 4
  open BufferTime Char 4
  open Custody Char
  open Settlement Char
  open Solvency using (need)

  -- Append abcd, read ab. To fit EF as well we'd need six slots.
  without-move : need (space FourSlots.first) 2 ≡ 6
  without-move = refl

  with-move : need (space (compact FourSlots.first)) 2 ≡ 4
  with-move = refl

  room : Fits (rebase FourSlots.read-two) (toList "EF")
  room = Equivalence.to (fits-after (compact FourSlots.first) (toList "EF")) ℕ.≤-refl

  -- Same storage, cursors, net change and space profile at every shift
  -- boundary. One shift can still have done more work than the other.
  full = append empty (toList "abab") ℕ.≤-refl

  zero-net : (p : Path full full) → post (observe p) P.≈ᵀ P.εᵀ
  zero-net p = P.≈ᵀ-trans {post (observe p)} {4 // 4} {P.εᵀ} (balance (observe p)) refl

  zero-space : (p : Path full full) → space p ≡ P.εᵀ
  zero-space p = trans (sym (Solvency.▷-identityˡ (space p))) (Solvency.prefund (space p) (solvent p))

  wait : Path full full
  wait = get stay 0 z≤n

  module Stalled = Schedule (λ _ → full) (λ _ → wait)

  silent : ∀ {i j} (p : i ≤′ j) → delivered (window Stalled.history p) ≡ []
  silent ≤′-refl = refl
  silent (≤′-step p) rewrite silent p = refl

  never-paid : ¬ Settles Stalled.history
  never-paid paid with paid 0
  ... | j , p , suffix rest eq with trans eq (silent p)
  ... | ()

  alternate : ℕ → Path full full
  alternate 0 = wait
  alternate 1 = put (compact (get stay 2 (s≤s (s≤s z≤n)))) (toList "ab") ℕ.≤-refl
  alternate (suc (suc i)) = alternate i

  module Moving = Schedule (λ _ → full) alternate

  in-two : ∀ i → AtLeast 1 (delivered (window {i} Moving.history (≤′-step (≤′-step ≤′-refl))))
  in-two 0 = s≤s z≤n
  in-two 1 = s≤s z≤n
  in-two (suc (suc i)) = in-two i

  always-paid : Settles Moving.history
  always-paid = settlement {Moving.history} λ i _ → suc (suc i) , ≤′-step (≤′-step ≤′-refl) , in-two i
