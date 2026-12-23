{-# OPTIONS --safe #-}

module Pacioli.Turnover where

open import Algebra.Bundles using (AbelianGroup; CommutativeMonoid)
open import Data.Bool.Base using (true)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (_×_; _,_)
open import Data.Vec.Functional using (tail)
open import Function.Bundles using (_⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality.Core as Eq using (_≡_; _≗_; cong; cong₂)

open import Pacioli.Accounting using (module Accounting; module Columns)
open import Pacioli.Core using (debit; credit; _//_)
open import Pacioli.Forest using (module Forest)
open import Pacioli.Geometry using (module Geometry)
open import Pacioli.Incidence using (module Incidence)
open import Pacioli.Ledger using (module Bookkeeping)
open import Pacioli.Reporting using (module Reporting)
open import Pacioli.Vectors using (module NonNegativeVectors)

module Turnover (m : ℕ) where
  open Columns m
  open Reporting m
  open Incidence m
  open AbelianGroup P.abelianGroup renaming (Carrier to T)
  private
    variable n k : ℕ
    module M = CommutativeMonoid (NonNegativeVectors.Amounts m)

    -- Take one column from each book. Summing columns and choosing
    -- whose column to take can be done in either order.
    splice : T → T → T
    splice x y = debit x // credit y

    mix : Row n → Row n → Row n
    mix f g i = splice (f i) (g i)

    mix-total : ∀ (f g : Row n) → Accounting.total m n (mix f g) ≡
      splice (Accounting.total m n f) (Accounting.total m n g)
    mix-total {ℕ.zero} f g = Eq.refl
    mix-total {ℕ.suc n} f g = cong (splice (f zero) (g zero) ∙_) (mix-total (tail f) (tail g))

    place : ∀ (i : Fin n) x y j → δ i (splice x y) j ≡ splice (δ i x j) (δ i y j)
    place zero x y zero = Eq.refl
    place zero x y (suc j) = Eq.refl
    place (suc i) x y zero = Eq.refl
    place (suc i) x y (suc j) = place i x y j

    mix-report : ∀ (q : Fin n → Fin k) f g → collect q (mix f g) ≗ mix (collect q f) (collect q g)
    mix-report {ℕ.zero} q f g j = Eq.refl
    mix-report {ℕ.suc n} q f g j = cong₂ _∙_ (place (q zero) (f zero) (g zero) j)
      (mix-report (tail q) (tail f) (tail g) j)

  -- Pad both sides with the other book's credits. The debit comparison
  -- then *is* Pacioli equality; the credits match by commutativity.
  pad : T → T → T
  pad x y = x ∙ (credit y // credit y)

  unchanged : ∀ x y → pad x y ≈ x
  unchanged x y = trans (∙-congˡ idle) (identityʳ _)
    where
    idle : (credit y // credit y) ≈ ε
    idle = M.comm (credit y) M.ε

  match : ∀ x y → x ≈ y → pad x y ≡ pad y x
  match x y eq = cong₂ _//_ eq (M.comm (credit x) (credit y))

  pad-row : Row n → Row n → Row n
  pad-row f g i = pad (f i) (g i)

  pad-report : ∀ (q : Fin n → Fin k) f g → collect q (pad-row f g) ≗ pad-row (collect q f) (collect q g)
  pad-report q f g j = Eq.trans (collect-∙ q f (mix rev g) j)
    (cong (collect q f j ∙_) (Eq.trans (mix-report q rev g j)
      (cong (λ x → splice x (collect q g j)) (collect-⁻¹ q g j))))
    where rev = λ i → g i ⁻¹

  module Pair {n k l : ℕ} (q : Fin n → Fin k) (r : Fin n → Fin l) (p : Forest.Mask n) where
    open Bookkeeping m n using (Ledger; ledger; entries; balanced)
    module Net = Geometry.Balances q r m
    private
      module A = Accounting m n
      open import Algebra.Properties.Monoid.Sum monoid using (sum-cong-≋; sum-cong-≗)

    Same : Ledger → Ledger → Set
    Same b c = (collect q (entries b) ≗ collect q (entries c)) ×
               (collect r (entries b) ≗ collect r (entries c)) ×
               (∀ i → p i ≡ true → entries b i ≡ entries c i)

    Reads : Fin n → Set
    Reads i = ∀ b c → Same b c → entries b i ≡ entries c i

    private
      padded : Ledger → Ledger → Ledger
      padded b c = ledger (pad-row f g) (trans (sum-cong-≋ {x = pad-row f g} {y = f}
        (λ i → unchanged (f i) (g i))) (balanced b))
        where f = entries b; g = entries c

      -- Equal gross reports imply equal trial totals. We can therefore
      -- splice these particular books without breaking the trial balance.
      middle : ∀ b c → Same b c → Ledger
      middle b c (left , _) = ledger (mix f g) (trans (reflexive (Eq.trans (mix-total f g)
        (cong (splice (A.total f)) totals))) (balanced b))
        where
        f = entries b; g = entries c
        totals = Eq.trans (Eq.sym (total-collect q g))
          (Eq.trans (Eq.sym (sum-cong-≗ {x = collect q f} {y = collect q g} left)) (total-collect q f))

    -- Even if the goal is just the net on i, seeing all the turnover
    -- cannot make a universally impossible reconstruction possible.
    padding : ∀ i → (∀ b c → Same b c → entries b i ≈ entries c i) → Net.Reads p i
    padding i read b c x y saved = trans (sym (unchanged (f i) (g i)))
      (trans (read (padded b c) (padded c b)
        (both q x , both r y , λ a h → match (f a) (g a) (saved a h))) (unchanged (g i) (f i)))
      where
      f = entries b; g = entries c
      both : ∀ {h} (u : Fin n → Fin h) → collect u f ≃ collect u g →
        collect u (pad-row f g) ≗ collect u (pad-row g f)
      both u eq j = Eq.trans (pad-report u f g j)
        (Eq.trans (match _ _ (eq j)) (Eq.sym (pad-report u g f j)))

    -- Even one account is recoverable gross exactly when it was
    -- recoverable net. This tests uniqueness, not existence of a lift.
    columns : ∀ i → Reads i ⇔ Net.Reads p i
    columns i = mk⇔ (λ read → padding i (λ b c same → reflexive (read b c same))) gross
      where
      gross : Net.Reads p i → Reads i
      gross read b c same@(x , y , saved) = cong₂ _//_
        (P.∙-cancelʳ (credit (g i)) _ _ (read d c (fst q x) (fst r y) keep))
        (NonNegativeVectors.+-cancelˡ m (debit (f i)) _ _ (read d b (snd q x) (snd r y) kept))
        where
        f = entries b; g = entries c
        d = middle b c same
        fst : ∀ {h} (u : Fin n → Fin h) → collect u f ≗ collect u g → collect u (mix f g) ≃ collect u g
        fst u eq j = reflexive (Eq.trans (mix-report u f g j) (cong (λ z → splice z (collect u g j)) (eq j)))
        snd : ∀ {h} (u : Fin n → Fin h) → collect u f ≗ collect u g → collect u (mix f g) ≃ collect u f
        snd u eq j = trans (fst u eq j) (sym (reflexive (eq j)))
        keep : Agree p (mix f g) g
        keep j h = reflexive (cong (λ z → splice z (g j)) (saved j h))
        kept : Agree p (mix f g) f
        kept j h = trans (keep j h) (sym (reflexive (saved j h)))
