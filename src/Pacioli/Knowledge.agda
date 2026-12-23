{-# OPTIONS --safe #-}

module Pacioli.Knowledge where

open import Data.Bool.Base using (Bool; false; true; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; length; take)
open import Data.List.Properties using (++-monoid; ++-cancelʳ; ++-identityʳ)
open import Data.Nat.Base using (ℕ; suc; _≤′_; ≤′-refl; ≤′-step; _≤_; _<_)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Function.Base using (_∘_)
open import Function.Bundles using (_⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst; module ≡-Reasoning)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Pacioli.Custody
open import Pacioli.Handoff
open import Pacioli.LinearBuffer
open import Pacioli.Odometer
open import Pacioli.Retry
open import Pacioli.Settlement

-- The sink's budgets are private. Fix the calls that got replies and
-- let the sender keep every local state, including every returned tag.
module Knowledge {A : Set} {N : ℕ} (input : LinearBuffer.Buffer A N) (tag : Odometer.Tag N)
  (budget : ℕ → ℕ) (reply : ℕ → Bool) where
  open LinearBuffer A N
  open Custody A
  open Handoff A N
  open Settlement A
  open ≡-Reasoning
  open import Algebra.Properties.Monoid.Divisibility (++-monoid A) using (∣ˡ-trans)
  module R (b : ℕ → ℕ) = Retry input tag b reply
  module Actual = R budget

  view : Link → Buffer × Odometer.Tag N
  view x = source x , confirmed x

  SameThrough : ℕ → (ℕ → ℕ) → Set
  SameThrough j b = ∀ {i} → i ≤′ j → view (R.state b i) ≡ view (Actual.state i)

  record PossibleGap (j : ℕ) (w : List A) : Set where
    constructor witness
    field
      offers : ℕ → ℕ
      indistinguishable : SameThrough j offers
      hidden : pending (R.state offers j) ≡ w

    output = R.Sink.sent offers j

  open PossibleGap public

  Certain : ℕ → List A → Set
  Certain j w = ∀ b → SameThrough j b → w ⊑ R.Sink.sent b j

  private
    -- Replace the budget from call i onwards, preserving every earlier
    -- step on both sides. The new budget at i can be chosen freely.
    change : (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ
    change b i n k with k ℕ.<? i
    ... | yes _ = b k
    ... | no  _ = n

    now : ∀ b i n → change b i n i ≡ n
    now b i n with i ℕ.<? i
    ... | yes lt = ⊥-elim (ℕ.1+n≰n lt)
    ... | no _   = refl

    earlier : ∀ b i n k → k < i → change b i n k ≡ b k
    earlier b i n k lt with k ℕ.<? i
    ... | yes _ = refl
    ... | no ge = ⊥-elim (ge lt)

    past : ∀ b i n k → k ≤ i → R.state (change b i n) k ≡ R.state b k
    past b i n 0 _ = refl
    past b i n (suc k) lt = cong (λ x → if reply k then release x else x)
      (cong₂ commit (past b i n k (ℕ.<⇒≤ lt)) (earlier b i n k lt))

    silent : ∀ b i → reply i ≡ false → R.state b (suc i) ≡ commit (R.state b i) (b i)
    silent b i = cong (λ r → if r then release x else x)
      where x = commit (R.state b i) (b i)

    clear : ∀ b i → reply i ≡ true → pending (R.state b (suc i)) ≡ []
    clear b i ok = trans (cong (λ r → pending (if r then release x else x)) ok)
      (cong (λ k → take k (retained (release x))) (Odometer.same N (current x)))
      where x = commit (R.state b i) (b i)

    -- Start with a compatible run owing no receipts. The hidden step
    -- can put any prefix of the sender's retained word on that account.
    extend : ∀ i → reply i ≡ false → PossibleGap i [] → ∀ n →
      PossibleGap (suc i) (take n (retained (Actual.state (suc i))))
    extend i lost (witness b same empty′) n = witness other looks amount
      where
      other = change b i n
      x = R.state b i
      step : R.state other (suc i) ≡ commit x n
      step = trans (silent other i lost) (cong₂ commit (past b i n i ℕ.≤-refl) (now b i n))

      visible : view x ≡ view (Actual.state (suc i))
      visible = trans (same ≤′-refl) (sym (cong view (silent budget i lost)))

      looks : SameThrough (suc i) other
      looks ≤′-refl = trans (cong view step) visible
      looks {m} (≤′-step p) = trans (cong view (past b i n m (ℕ.≤′⇒≤ p))) (same p)

      amount : pending (R.state other (suc i)) ≡ take n (retained (Actual.state (suc i)))
      amount = begin
        pending (R.state other (suc i))          ≡⟨ cong pending step ⟩
        pending (commit x n)                    ≡⟨ sym (fifo (receipts (send x n))) ⟩
        pending x ++ accept x n                 ≡⟨ cong (_++ accept x n) empty′ ⟩
        take n (owed x)                         ≡⟨ cong (take n) (cong (_++ owed x) (sym empty′)) ⟩
        take n (pending x ++ owed x)            ≡⟨ cong (take n) (split x) ⟩
        take n (retained x)                     ≡⟨ cong (take n ∘ unread ∘ proj₁) visible ⟩
        take n (retained (Actual.state (suc i))) ∎

  -- At every cut an indistinguishable execution exists in which the
  -- sink got exactly the acknowledged bytes and nothing else.
  least : ∀ j → PossibleGap j []
  least 0 = witness budget (λ _ → refl) (cong (λ n → take n (unread input)) (Odometer.same N tag))
  least (suc i) = choose (reply i) refl
    where
    choose : ∀ r → reply i ≡ r → PossibleGap (suc i) []
    choose false lost = extend i lost (least i) 0
    choose true ok = witness budget (λ _ → refl) (clear budget i ok)

  heard : ∀ i → reply i ≡ true → ∀ w → PossibleGap (suc i) w ⇔ (w ≡ [])
  heard i ok w = mk⇔ (λ p → trans (sym (hidden p)) (clear (offers p) i ok))
    (λ { refl → least (suc i) })

  missed : ∀ i → reply i ≡ false → ∀ w → PossibleGap (suc i) w ⇔ (w ⊑ retained (Actual.state (suc i)))
  missed i lost w = mk⇔ forward backward
    where
    forward : PossibleGap (suc i) w → w ⊑ retained (Actual.state (suc i))
    forward (witness b same eq) = suffix (owed x) (trans (cong (_++ owed x) (sym eq))
      (trans (split x) (cong (unread ∘ proj₁) (same ≤′-refl))))
      where x = R.state b (suc i)

    prefix : ∀ (u v : List A) → take (length u) (u ++ v) ≡ u
    prefix [] v = refl
    prefix (a ∷ u) v = cong (a ∷_) (prefix u v)

    backward : w ⊑ retained (Actual.state (suc i)) → PossibleGap (suc i) w
    backward (suffix v eq) = subst (PossibleGap (suc i))
      (trans (cong (take (length w)) (sym eq)) (prefix w v)) (extend i lost (least i) (length w))

  -- None of the witnesses can change what has already been released.
  account : ∀ {j w} (p : PossibleGap j w) → output p ≡ Actual.Sender.sent j ++ w
  account {j} (witness b same eq) = trans (R.lag b j) (cong₂ _++_ paid eq)
    where
    book : ∀ b j → unread input ≡ R.Sender.sent b j ++ retained (R.state b j)
    book b j = trans (R.Sender.checkpoint b j) (cong (R.Sender.sent b j ++_) (R.stock b j))

    paid : R.Sender.sent b j ≡ Actual.Sender.sent j
    paid = ++-cancelʳ (retained (Actual.state j)) _ _ (trans
      (cong (R.Sender.sent b j ++_) (sym (cong (unread ∘ proj₁) (same ≤′-refl))))
      (trans (sym (book b j)) (book budget j)))

  -- The released word is the longest prefix the sender can certify,
  -- even with the entire local history available for inspection.
  certain : ∀ j w → Certain j w ⇔ (w ⊑ Actual.Sender.sent j)
  certain j w = mk⇔ forward (λ paid b same → ∣ˡ-trans paid (suffix _ (sym (account (witness b same refl)))))
    where
    forward : Certain j w → w ⊑ Actual.Sender.sent j
    forward proof = subst (w ⊑_) (trans (account (least j)) (++-identityʳ _))
      (proof (offers (least j)) (indistinguishable (least j)))

module ThreeHistories where
  open import Data.Char.Base using (Char)
  open import Data.Fin.Patterns using (0F)
  open import Data.String.Base using (String; fromList; toList)
  open import Function.Bundles using (Equivalence)
  open Settlement Char
  open Knowledge FourSlots.full 0F FinalReply.budget FinalReply.first-and-third

  -- Ask for a possible gap. Run the budget schedule the proof constructs.
  middle : PossibleGap 2 (toList "c")
  middle = Equivalence.from (missed 1 refl (toList "c")) (suffix (toList "d") refl)

  full : PossibleGap 2 (toList "cd")
  full = Equivalence.from (missed 1 refl (toList "cd")) (suffix [] refl)

  alternatives : List String
  alternatives = fromList (output (least 2)) ∷ fromList (output middle) ∷ fromList (output full) ∷ []

  three : alternatives ≡ "ab" ∷ "abc" ∷ "abcd" ∷ []
  three = refl

  after : Certain 3 (toList "abcd")
  after = Equivalence.from (certain 3 (toList "abcd")) (suffix [] refl)
