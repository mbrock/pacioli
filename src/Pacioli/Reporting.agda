{-# OPTIONS --safe #-}

module Pacioli.Reporting where

open import Algebra.Bundles using (AbelianGroup; CommutativeMonoid; Group)
import Algebra.Morphism.Structures as Morphism
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using ([]; _∷_; map)
open import Data.List.Relation.Binary.Pointwise.Base using (Pointwise; []; _∷_)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Vec.Functional using (Vector; tail)
open import Function.Base using (id; _∘_)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality as Eq
  using (_≡_; _≢_; _≗_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Decidable.Core using (yes; no)

open import Pacioli.Accounting using (module Columns; module Accounting)
open import Pacioli.Core using (T-Account; _//_; DB; CB)
open import Pacioli.Ledger using (module Bookkeeping)
open import Pacioli.Vectors using (module NonNegativeVectors)

module Reporting (m : ℕ) where
  open Columns m
  open P using (_∙ᵀ_; εᵀ; _⁻¹ᵀ; _≈ᵀ_)

  private
    variable n k l : ℕ
    T = T-Account Amount
    module M = CommutativeMonoid (NonNegativeVectors.Amounts m)

    -- The same addition as in the Pacioli group, but keep both columns.
    -- In particular [40 // 40] is different from [0 // 0].
    gross : CommutativeMonoid 0ℓ 0ℓ
    gross = record
      { Carrier = T ; _≈_ = _≡_ ; _∙_ = _∙ᵀ_ ; ε = εᵀ
      ; isCommutativeMonoid = record
        { isMonoid = record
          { isSemigroup = record
            { isMagma = record { isEquivalence = Eq.isEquivalence ; ∙-cong = cong₂ _∙ᵀ_ }
            ; assoc = λ { (a // b) (c // d) (e // f) →
                cong₂ _//_ (M.assoc a c e) (M.assoc b d f) } }
          ; identity = (λ { (a // b) → cong₂ _//_ (M.identityˡ a) (M.identityˡ b) })
                     , (λ { (a // b) → cong₂ _//_ (M.identityʳ a) (M.identityʳ b) }) }
        ; comm = λ { (a // b) (c // d) → cong₂ _//_ (M.comm a c) (M.comm b d) } } }

    open CommutativeMonoid gross using (identityˡ; identityʳ)
    open import Algebra.Properties.CommutativeMonoid.Sum gross
      using (sum; sum-cong-≗; sum-replicate-zero; ∑-distrib-+; ∑-comm)

    -- At a fixed destination a posting either arrives intact or contributes zero.
    at : (i j : Fin k) (law : (T → T) → Set) → law id → law (λ _ → εᵀ) →
      law (λ t → δ i t j)
    at zero    zero    law here away = here
    at zero    (suc j) law here away = away
    at (suc i) zero    law here away = away
    at (suc i) (suc j) law here away = at i j law here away

  module Gross = CommutativeMonoid gross

  sum-δ : (i : Fin k) (t : T) → sum (δ i t) ≡ t
  sum-δ {ℕ.suc k} zero t = trans (cong (t ∙ᵀ_) (sum-replicate-zero k)) (identityʳ t)
  sum-δ (suc i) t = trans (identityˡ _) (sum-δ i t)

  δ-here : ∀ (i : Fin k) t → δ i t i ≡ t
  δ-here zero t = refl
  δ-here (suc i) t = δ-here i t

  δ-away : ∀ (i j : Fin k) t → i ≢ j → δ i t j ≡ εᵀ
  δ-away zero zero t neq = ⊥-elim (neq refl)
  δ-away zero (suc j) t neq = refl
  δ-away (suc i) zero t neq = refl
  δ-away (suc i) (suc j) t neq = δ-away i j t (λ eq → neq (cong suc eq))

  δ-ε : ∀ (a : Fin n) j → δ a εᵀ j ≡ εᵀ
  δ-ε a j = at a j (λ put → put εᵀ ≡ εᵀ) refl refl

  δ-∙ : ∀ (a : Fin n) x y j → δ a (x ∙ᵀ y) j ≡ δ a x j ∙ᵀ δ a y j
  δ-∙ a x y j = at a j (λ put → put (x ∙ᵀ y) ≡ put x ∙ᵀ put y) refl (sym (identityˡ εᵀ))

  -- Push a row along a map of account names. No normal sides or prices enter.
  collect : (Fin n → Fin k) → Vector T n → Vector T k
  collect q f j = sum (λ i → δ (q i) (f i) j)

  collect-cong : (q : Fin n → Fin k) {f g : Vector T n} → f ≗ g → collect q f ≗ collect q g
  collect-cong q eq j = sum-cong-≗ λ i → cong (λ t → δ (q i) t j) (eq i)

  collect-map : {p q : Fin n → Fin k} → p ≗ q → ∀ f → collect p f ≗ collect q f
  collect-map eq f j = sum-cong-≗ λ i → cong (λ a → δ a (f i) j) (eq i)

  collect-ε : (q : Fin n → Fin k) → collect q (λ _ → εᵀ) ≗ (λ _ → εᵀ)
  collect-ε {n} q j = trans (sum-cong-≗ λ i → δ-ε (q i) j) (sum-replicate-zero n)

  collect-miss : ∀ (q : Fin n → Fin k) f j → (∀ i → q i ≢ j) → collect q f j ≡ εᵀ
  collect-miss {n} q f j miss = trans
    (sum-cong-≗ λ i → δ-away (q i) j (f i) (miss i)) (sum-replicate-zero n)

  collect-singleton : ∀ (q : Fin n → Fin k) f i → (∀ a → q i ≡ q a → i ≡ a) →
    collect q f (q i) ≡ f i
  collect-singleton q f i only = trans (sum-cong-≗ step) (sum-δ i (f i))
    where
    step : ∀ a → δ (q a) (f a) (q i) ≡ δ i (f i) a
    step a with i ≟ a
    ... | yes refl = trans (δ-here (q i) (f i)) (sym (δ-here i (f i)))
    ... | no ne = trans (δ-away (q a) (q i) (f a) (λ eq → ne (only a (sym eq))))
      (sym (δ-away i a (f i) ne))

  collect-const : ∀ (c : Fin k) (f : Vector T n) →
    collect (λ _ → c) f ≗ δ c (Accounting.total m n f)
  collect-const {n = n} c f j = at c j (λ put → sum (put ∘ f) ≡ put (Accounting.total m n f))
    refl (sum-replicate-zero n)

  -- A one-line report of a balanced book has zero net balance, even if
  -- there are unused lines in the target or no accounts at all.
  pooled : ∀ (q : Fin n → Fin k) → (∀ i a → q i ≡ q a) →
    ∀ f → Accounting.Balanced m n f → ∀ j → collect q f j ≈ᵀ εᵀ
  pooled {ℕ.zero} q same f ok j = P.≈ᵀ-refl
  pooled {ℕ.suc n} q same f ok j = G.trans
    (G.reflexive (trans (collect-map (λ i → same i zero) f j) (collect-const (q zero) f j)))
    (at (q zero) j (λ put → put (Accounting.total m (ℕ.suc n) f) ≈ᵀ εᵀ) ok G.refl)
    where module G = AbelianGroup P.abelianGroup

  collect-∙ : (q : Fin n → Fin k) (f g : Vector T n) →
    collect q (λ i → f i ∙ᵀ g i) ≗ (λ j → collect q f j ∙ᵀ collect q g j)
  collect-∙ q f g j = trans
    (sum-cong-≗ λ i → δ-∙ (q i) (f i) (g i) j)
    (∑-distrib-+ (λ i → δ (q i) (f i) j) (λ i → δ (q i) (g i) j))

  collect-⁻¹ : (q : Fin n → Fin k) (f : Vector T n) →
    collect q (λ i → f i ⁻¹ᵀ) ≗ (λ j → collect q f j ⁻¹ᵀ)
  collect-⁻¹ {ℕ.zero}  q f j = refl
  collect-⁻¹ {ℕ.suc n} q f j = cong₂ _∙ᵀ_
    (at (q zero) j (λ put → put (f zero ⁻¹ᵀ) ≡ put (f zero) ⁻¹ᵀ) refl refl)
    (collect-⁻¹ (tail q) (tail f) j)

  collect-δ : ∀ (q : Fin n → Fin k) i t → collect q (δ i t) ≗ δ (q i) t
  collect-δ q zero t j = trans
    (cong (δ (q zero) t j ∙ᵀ_) (collect-ε (tail q) j)) (identityʳ _)
  collect-δ q (suc i) t j = trans
    (cong₂ _∙ᵀ_ (δ-ε (q zero) j) (collect-δ (tail q) i t j))
    (identityˡ _)

  collect-swap : ∀ (q : Fin n → Fin k) x a b →
    collect q (Accounting.swapRow m n x a b) ≗ Accounting.swapRow m k x (q a) (q b)
  collect-swap q x a b j = trans (collect-∙ q (δ a d) (δ b c) j)
    (cong₂ _∙ᵀ_ (collect-δ q a d j) (collect-δ q b c j))
    where d = P.embed DB x; c = P.embed CB x

  collect-id : (f : Vector T n) → collect id f ≗ f
  collect-id {ℕ.suc n} f zero = trans (cong (f zero ∙ᵀ_) (sum-replicate-zero n)) (identityʳ _)
  collect-id {ℕ.suc n} f (suc i) = trans (identityˡ _) (collect-id (tail f) i)

  -- If u moves postings only between fixed points of p, one of the two
  -- copies stays put. The other ends up where u followed by p sends it.
  collect-overlap : ∀ (p u : Fin n → Fin n) → (∀ i → u i ≢ i → p i ≡ i × p (u i) ≡ u i) →
    ∀ f j → collect p f j ∙ᵀ collect u f j ≡ f j ∙ᵀ collect (p ∘ u) f j
  collect-overlap {n} p u within f j = trans (sym (∑-distrib-+ (send p) (send u)))
    (trans (sum-cong-≗ step) (trans (∑-distrib-+ (send id) (send (p ∘ u)))
      (cong (_∙ᵀ collect (p ∘ u) f j) (collect-id f j))))
    where
    send : (Fin n → Fin n) → Vector T n
    send g i = δ (g i) (f i) j
    step : ∀ i → send p i ∙ᵀ send u i ≡ send id i ∙ᵀ send (p ∘ u) i
    step i with u i ≟ i
    ... | yes fixed rewrite fixed = Gross.comm _ _
    ... | no moved rewrite proj₁ (within i moved) | proj₂ (within i moved) = refl

  collect-∘ : (q : Fin n → Fin k) (r : Fin k → Fin l) (f : Vector T n) →
    collect r (collect q f) ≗ collect (r ∘ q) f
  collect-∘ {ℕ.zero}  q r f = collect-ε r
  collect-∘ {ℕ.suc n} q r f j = trans
    (collect-∙ r (δ (q zero) (f zero)) (collect (tail q) (tail f)) j)
    (cong₂ _∙ᵀ_ (collect-δ r (q zero) (f zero) j) (collect-∘ (tail q) r (tail f) j))

  -- Even an unbalanced row has exactly the same two trial totals afterwards.
  total-collect : (q : Fin n → Fin k) (f : Vector T n) →
    Accounting.total m k (collect q f) ≡ Accounting.total m n f
  total-collect q f = trans (∑-comm (λ j i → δ (q i) (f i) j))
    (sum-cong-≗ λ i → sum-δ (q i) (f i))

  collect-net : (q : Fin n → Fin k) (f g : Vector T n) → (∀ i → f i ≈ᵀ g i) →
    ∀ j → collect q f j ≈ᵀ collect q g j
  collect-net q f g eq j = sum-cong-≋ {x = λ i → δ (q i) (f i) j} {y = λ i → δ (q i) (g i) j}
    λ i → at (q i) j (λ put → put (f i) ≈ᵀ put (g i)) (eq i) P.≈ᵀ-refl
    where open import Algebra.Properties.Monoid.Sum (AbelianGroup.monoid P.abelianGroup)

  module Along {n k : ℕ} (q : Fin n → Fin k) where
    private
      module A = Accounting m n
      module B = Accounting m k
      module L = Bookkeeping m n
      module R = Bookkeeping m k

    balanced : ∀ f → A.Balanced f → B.Balanced (collect q f)
    balanced f ok rewrite total-collect q f = ok

    transaction : A.Tx → B.Tx
    transaction (f , ok) = collect q f , balanced f ok

    hom : Morphism.IsGroupHomomorphism (Group.rawGroup A.TxGroup) (Group.rawGroup B.TxGroup) transaction
    hom = record
      { isMonoidHomomorphism = record
        { isMagmaHomomorphism = record
          { isRelHomomorphism = record { cong = λ {x} {y} → collect-net q (proj₁ x) (proj₁ y) }
          ; homo = λ x y j → reflexive (collect-∙ q (proj₁ x) (proj₁ y) j) }
        ; ε-homo = λ j → reflexive (collect-ε q j) }
      ; ⁻¹-homo = λ x j → reflexive (collect-⁻¹ q (proj₁ x) j) }
      where open AbelianGroup P.abelianGroup using (reflexive)

    ledger : L.Ledger → R.Ledger
    ledger (L.ledger f ok) = R.ledger (collect q f) (balanced f ok)

    -- This version also covers journals compiled from named, dated lines.
    Related : A.Tx → B.Tx → Set
    Related x y = collect q (proj₁ x) ≗ proj₁ y

    post-related : ∀ b c → collect q (L.entries b) ≗ R.entries c →
      ∀ {xs ys} → Pointwise Related xs ys →
      collect q (L.entries (L.postJournal b xs)) ≗ R.entries (R.postJournal c ys)
    post-related b c start [] = start
    post-related (L.ledger f bf) (R.ledger g bg) start {x ∷ xs} {y ∷ ys} (step ∷ rest) =
      post-related (L.ledger (proj₁ u) (proj₂ u)) (R.ledger (proj₁ v) (proj₂ v))
        (λ j → trans (collect-∙ q f (proj₁ x) j) (cong₂ _∙ᵀ_ (start j) (step j))) rest
      where u = A.post (f , bf) x; v = B.post (g , bg) y

    post-journal : ∀ b xs → collect q (L.entries (L.postJournal b xs)) ≗
      R.entries (R.postJournal (ledger b) (map transaction xs))
    post-journal b xs = post-related b (ledger b) (λ _ → refl) (steps xs)
      where
      steps : ∀ ts → Pointwise Related ts (map transaction ts)
      steps []       = []
      steps (t ∷ ts) = (λ _ → refl) ∷ steps ts

  -- Every line of a quotient has a source name. Lifting the whole balance
  -- to these representatives gives one possible set of books, not a recovery.
  module Quotient {n k : ℕ} (q : Fin n → Fin k) (s : Fin k → Fin n) (covers : q ∘ s ≗ id) where
    section : ∀ f → collect q (collect s f) ≗ f
    section f j = trans (collect-∘ s q f j) (trans (collect-map covers f j) (collect-id f j))

    onto : (t : Accounting.Tx m k) →
      proj₁ (Along.transaction q (Along.transaction s t)) ≗ proj₁ t
    onto t = section (proj₁ t)
