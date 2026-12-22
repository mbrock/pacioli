{-# OPTIONS --safe #-}

module Pacioli.Closing where

open import Data.Bool.Base using (Bool; true; false)
import Data.Bool.Properties as Bool
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ; suc; _+_; _∸_; _^_; _<_; s≤s)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (∃; _×_; _,_; proj₁)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)
import Data.Unit.Properties as Unit
open import Function.Base using (id; const)
open import Function.Bundles using (_⇔_; mk⇔; Equivalence; _↣_; mk↣)
open import Relation.Binary.Definitions using (Decidable; DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (does; dec-true; dec-false; _×?_)
open import Pacioli.Core using (T-Account; _//_; debit; credit)
open import Pacioli.Distinctions
open import Pacioli.Permission
open import Pacioli.RingBuffer

-- A one-bit receipt. Stamp the first, second, fourth, eighth, ... delivery.
module Milestones where
  open import Data.Nat.Logarithm

  stamp : ℕ → Bool
  stamp n = does (n ℕ.≟ 2 ^ ⌊log₂ n ⌋)

  private
    hit : ∀ k → stamp (2 ^ k) ≡ true
    hit k rewrite ⌊log₂[2^n]⌋≡n k = dec-true (2 ^ k ℕ.≟ 2 ^ k) refl

    miss : ∀ k n → 2 ^ k < n → n < 2 ^ suc k → stamp n ≡ false
    miss k n lo hi = dec-false (n ℕ.≟ 2 ^ ⌊log₂ n ⌋) gap
      where
      gap : n ≢ 2 ^ ⌊log₂ n ⌋
      gap eq with ℕ.≤-<-connex ⌊log₂ n ⌋ k
      ... | inj₁ j≤k = ℕ.<-irrefl (sym eq) (ℕ.≤-<-trans (ℕ.^-monoʳ-≤ 2 j≤k) lo)
      ... | inj₂ k<j = ℕ.<-irrefl eq (ℕ.<-≤-trans hi (ℕ.^-monoʳ-≤ 2 k<j))

  -- Move the smaller count to a power of two above both. The larger
  -- then falls strictly between this power and the next one.
  separate : ∀ {x y} → x < y → ∃ λ n → stamp (x + n) ≢ stamp (y + n)
  separate {x} {y} lt = n , λ eq → clash (trans (sym left) (trans eq right))
    where
    k = ⌈log₂ suc y ⌉
    p = 2 ^ k
    n = p ∸ x
    above : y < p
    above = n≤2^⌈log₂n⌉ (suc y)
    exact : x + n ≡ p
    exact = ℕ.m+[n∸m]≡n (ℕ.<⇒≤ (ℕ.<-trans lt above))
    left = trans (cong stamp exact) (hit k)
    right = miss k (y + n) (subst (_< y + n) exact (ℕ.+-monoˡ-< n lt))
      (ℕ.+-mono-<-≤ above (ℕ.≤-trans (ℕ.m∸n≤m p x) (ℕ.m≤m+n p 0)))
    clash : true ≢ false
    clash ()

  unique : ∀ x y → (∀ n → stamp (x + n) ≡ stamp (y + n)) → x ≡ y
  unique x y same = ℕ.≤-antisym (ℕ.≮⇒≥ λ lt → let n , diff = separate lt in diff (sym (same n)))
    (ℕ.≮⇒≥ λ lt → let n , diff = separate lt in diff (same n))

module Closing (N : ℕ) (slot : 0 < N) where
  open RingBuffer N
  open Permission N using (Request; read; write; _⊢_; stop; put; get; check; _≈_; replay)
  open import Algebra.Properties.AbelianGroup P.abelianGroup using (∙-cancelʳ)

  postings : List Request → T-Account ℕ
  postings [] = P.εᵀ
  postings (write ∷ u) = enqueuePosting P.∙ᵀ postings u
  postings (read ∷ u) = dequeuePosting P.∙ᵀ postings u

  final : Verified → List Request → T-Account ℕ
  final b u = account (state b) P.∙ᵀ postings u

  finish : ∀ {b u} → b ⊢ u → Verified
  finish {b} stop = b
  finish (put _ more) = finish more
  finish (get _ more) = finish more

  -- Even the gross figures agree with executing the permitted plan.
  posted : ∀ {b u} (run : b ⊢ u) → account (state (finish run)) ≡ final b u
  posted stop = cong₂ _//_ (sym (ℕ.+-identityʳ _)) (sym (ℕ.+-identityʳ _))
  posted (put _ more) = trans (posted more) (cong₂ _//_ (sym (ℕ.+-suc _ _)) refl)
  posted (get _ more) = trans (posted more) (cong₂ _//_ refl (sym (ℕ.+-suc _ _)))

  -- Drain k items, then send n more through the same slot.
  drain : ℕ → ℕ → List Request
  drain 0 0 = []
  drain 0 (suc n) = write ∷ read ∷ drain 0 n
  drain (suc k) n = read ∷ drain k n

  private
    legal : ∀ k n b → k + tail (state b) ≡ head (state b) → b ⊢ drain k n
    legal 0 0 b eq = stop
    legal 0 (suc n) b eq = put room (get (s≤s (noUnderflow (proof b))) (legal 0 n _ (cong suc eq)))
      where
      room : HasRoom (state b)
      room = subst (_< tail (state b) + N) eq (ℕ.m<m+n _ slot)
    legal (suc k) n b eq = get item (legal k n _ (trans (ℕ.+-suc k _) eq))
      where
      item : HasItem (state b)
      item = subst (tail (state b) <_) eq (s≤s (ℕ.m≤n+m _ k))

    tally : ∀ k n → postings (drain k n) ≡ (n // (k + n))
    tally 0 0 = refl
    tally 0 (suc n) rewrite tally 0 n = refl
    tally (suc k) n rewrite tally k n = refl

  module Receipt {A : Set} (print : ℕ → A) (_≟_ : DecidableEquality A) where
    -- Ask for a particular receipt at the end of a plan. Only an empty
    -- ring can issue one. At that cut lifetime writes equal deliveries.
    infix 4 _⊩_
    _⊩_ : Verified → List Request × A → Set
    b ⊩ (u , r) = b ⊢ u × final b u P.≈ᵀ P.εᵀ × print (debit (final b u)) ≡ r

    inspect : Decidable _⊩_
    inspect b (u , r) = check b u ×? (debit t + 0 ℕ.≟ credit t) ×? (print (debit t) ≟ r)
      where t = final b u

    open Questions _⊩_ inspect public

    probe : Verified → ℕ → List Request × A
    probe a n = drain (Occupancy (state a)) n , print (head (state a) + n)

    issue : ∀ a n → a ⊩ probe a n
    issue a n rewrite tally (Occupancy (state a)) n =
      legal _ n a (ℕ.m∸n+n≡m ok) , trans (ℕ.+-identityʳ _) cleared , refl
      where
      ok = noUnderflow (proof a)
      cleared = trans (cong (_+ n) (sym (ℕ.m+[n∸m]≡n ok)))
        (ℕ.+-assoc (tail (state a)) (Occupancy (state a)) n)

    SamePrints : Verified → Verified → Set
    SamePrints a b = ∀ n → print (head (state a) + n) ≡ print (head (state b) + n)

    private
      -- One common closing cancels the plan. Vary n to read the whole
      -- sequence of receipts, starting from the first possible close.
      recover : ∀ a b → SameAnswers a b → (a ≈ b × SamePrints a b)
      recover a b same = net , prints
        where
        also : ∀ n → b ⊩ probe a n
        also n = Equivalence.to (same (probe a n)) (issue a n)

        net : a ≈ b
        net with issue a 0 | also 0
        ... | _ , x , _ | _ , y , _ = ∙-cancelʳ (postings u) (account (state a)) (account (state b))
          (P.≈ᵀ-trans {final a u} {P.εᵀ} {final b u} x (sym y))
          where u = proj₁ (probe a 0)

        prints : SamePrints a b
        prints n with also n
        ... | _ , _ , eq rewrite tally (Occupancy (state a)) n = sym eq

      copy : ∀ a b → a ≈ b → SamePrints a b → ∀ t → a ⊩ t → b ⊩ t
      copy a b eq same (u , r) (run , empty-end , mark) = replay a b eq run ,
        P.≈ᵀ-trans {final b u} {final a u} {P.εᵀ}
          (P.∙ᵀ-cong {account (state b)} {account (state a)} {postings u} {postings u} (sym eq) refl)
          empty-end , trans (sym (same (debit (postings u)))) mark

    closing : ∀ a b → SameAnswers a b ⇔ (a ≈ b × SamePrints a b)
    closing a b = mk⇔ (recover a b) λ { (eq , same) t →
      mk⇔ (copy a b eq same t) (copy b a (sym eq) (λ n → sym (same n)) t) }

    gross : (∀ x y → (∀ n → print (x + n) ≡ print (y + n)) → x ≡ y) →
      ∀ a b → SameAnswers a b ⇔ (account (state a) ≡ account (state b))
    gross unique a b = mk⇔ forward λ eq → Equivalence.from (closing a b)
      (subst (account (state a) P.≈ᵀ_) eq refl , λ n → cong (λ t → print (debit t + n)) eq)
      where
      forward : SameAnswers a b → account (state a) ≡ account (state b)
      forward same = let net , prints = recover a b same
                         heads = unique _ _ prints
        in cong₂ _//_ heads (ℕ.+-cancelˡ-≡ _ _ _ (trans (cong (_+ tail (state a)) heads) (sym net)))

  module Blank = Receipt (const tt) Unit._≟_
  module Numbered = Receipt id ℕ._≟_
  module Stamped = Receipt Milestones.stamp Bool._≟_

  blank : ∀ a b → Blank.SameAnswers a b ⇔ (a ≈ b)
  blank a b = mk⇔ (λ same → proj₁ (Equivalence.to (Blank.closing a b) same))
    (λ eq → Equivalence.from (Blank.closing a b) (eq , λ _ → refl))

  numbered : ∀ a b → Numbered.SameAnswers a b ⇔ (account (state a) ≡ account (state b))
  numbered = Numbered.gross λ x y same → ℕ.+-cancelʳ-≡ 0 x y (same 0)

  one-bit : ∀ a b → Stamped.SameAnswers a b ⇔ (account (state a) ≡ account (state b))
  one-bit = Stamped.gross Milestones.unique

  -- Even considering only empty rings, the record needs infinitely many values.
  unbounded : ∀ {Record : Set} (save : Verified → Record) → Stamped.Audit.Adequate save → ℕ ↣ Record
  unbounded save good = mk↣ {to = λ n → save (closed n)} λ {i} {j} eq →
    cong debit (Equivalence.to (one-bit (closed i) (closed j)) (good (closed i) (closed j) eq))
    where
    closed : ℕ → Verified
    closed n = verified (ring n n) (safe ℕ.≤-refl (ℕ.m≤m+n n N))

module FourReceipts where
  open FourWrites
  open Closing 4 ℕ.0<1+n public

  -- W and WWR get the same stamp on draining. Send just one more item.
  first : wwr Stamped.⊩ Stamped.probe w 0
  first = Stamped.issue wwr 0

  later : Stamped.Audit.Lost AtClose.save w wwr
  later = refl , Stamped.probe w 1 , inj₁ (Stamped.issue w 1 , λ { (_ , _ , ()) })
