{-# OPTIONS --safe #-}

module Pacioli.Accounting where

open import Level using (0ℓ)
open import Algebra.Bundles using (AbelianGroup; Group)
import Algebra.Construct.Pointwise as Pointwise
import Algebra.Construct.Sub.Group
import Data.Nat.Base as ℕ
open import Data.Nat.Base using (ℕ)
open import Data.Vec.Functional as V using (Vector; replicate)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_; proj₁; Σ-syntax)
open import Relation.Binary.PropositionalEquality.Core using (_≗_; subst)

open import Pacioli.Core
open import Pacioli.Vectors using (module NonNegativeVectors)

-- A single posting can be placed on any chart with the same commodities.
module Columns (m : ℕ) where

  open NonNegativeVectors m using (Amounts; +-cancelˡ)

  Amount : Set
  Amount = NonNegativeVectors.Amount m

  module P = Pacioli Amounts +-cancelˡ

  δ : ∀ {k} → Fin k → T-Account Amount → Vector (T-Account Amount) k
  δ zero    v = v V.∷ replicate _ P.εᵀ
  δ (suc i) v = P.εᵀ V.∷ δ i v

module Accounting (m n : ℕ) where

  open Columns m public
  open AbelianGroup P.abelianGroup
    renaming (Carrier to T; _≈_ to _≈ᵀ_; _∙_ to _∙ᵀ_; ε to εᵀ; _⁻¹ to _⁻¹ᵀ)
  open import Relation.Binary.Reasoning.Setoid setoid

  open import Algebra.Properties.CommutativeMonoid.Sum commutativeMonoid
    using (sum; sum-cong-≗; ∑-distrib-+)
  open import Algebra.Properties.AbelianGroup P.abelianGroup
    using (⁻¹-∙-comm; ε⁻¹≈ε)

  RowGroup : AbelianGroup 0ℓ 0ℓ
  RowGroup = Pointwise.abelianGroup (Fin n) P.abelianGroup

  open AbelianGroup RowGroup using () renaming
    ( Carrier to Row ; _≈_ to _≈ᴿ_ ; _∙_ to _∙ᴿ_
    ; ε to εᴿ ; _⁻¹ to _⁻¹ᴿ ; refl to reflᴿ )

  total : Row → T
  total f = sum f

  Balanced : Row → Set
  Balanced f = total f ≈ᵀ εᵀ

  balanced-cong : ∀ {f g : Row} → f ≗ g → Balanced f → Balanced g
  balanced-cong eq = subst (_≈ᵀ εᵀ) (sum-cong-≗ eq)

  Tx : Set
  Tx = Σ[ f ∈ Row ] Balanced f

  total-ε : ∀ k → sum {k} (replicate k εᵀ) ≈ᵀ εᵀ
  total-ε ℕ.zero    = refl
  total-ε (ℕ.suc k) = trans (identityˡ _) (total-ε k)

  empty : Tx
  empty = εᴿ , total-ε n

  post : Tx → Tx → Tx
  post (f , bf) (g , bg) = (f ∙ᴿ g) , (begin
    total (f ∙ᴿ g)      ≈⟨ ∑-distrib-+ f g ⟩
    total f ∙ᵀ total g  ≈⟨ ∙-cong bf bg ⟩
    εᵀ ∙ᵀ εᵀ            ≈⟨ identityˡ εᵀ ⟩
    εᵀ                  ∎)

  total-δ : ∀ {k} (i : Fin k) v → sum (δ i v) ≈ᵀ v
  total-δ {ℕ.suc k} zero    v = trans (∙-congˡ (total-ε k)) (identityʳ v)
  total-δ           (suc i) v = trans (identityˡ _) (total-δ i v)

  swapRow : Amount → Fin n → Fin n → Row
  swapRow a debitAcct creditAcct =
    δ debitAcct (P.embed DB a) ∙ᴿ δ creditAcct (P.embed CB a)

  swapBalanced : ∀ a d c → Balanced (swapRow a d c)
  swapBalanced a d c = begin
    total (swapRow a d c)           ≈⟨ ∑-distrib-+ (δ d dr) (δ c cr) ⟩
    total (δ d dr) ∙ᵀ total (δ c cr) ≈⟨ ∙-cong (total-δ d dr) (total-δ c cr) ⟩
    dr ∙ᵀ cr                        ≈⟨ inverseʳ dr ⟩
    εᵀ                              ∎
    where
    dr = P.embed DB a
    cr = P.embed CB a

  swap : Amount → Fin n → Fin n → Tx
  swap a d c = swapRow a d c , swapBalanced a d c

  total-⁻¹ : ∀ {k} (f : Vector T k) → sum (λ i → f i ⁻¹ᵀ) ≈ᵀ (sum f) ⁻¹ᵀ
  total-⁻¹ {ℕ.zero}  f = sym ε⁻¹≈ε
  total-⁻¹ {ℕ.suc k} f =
    trans (∙-congˡ (total-⁻¹ (V.tail f)))
          (⁻¹-∙-comm (V.head f) (sum (V.tail f)))

  reverse : Tx → Tx
  reverse (f , bf) = (f ⁻¹ᴿ) , (begin
    total (f ⁻¹ᴿ)  ≈⟨ total-⁻¹ f ⟩
    (total f) ⁻¹ᵀ  ≈⟨ ⁻¹-cong bf ⟩
    εᵀ ⁻¹ᵀ         ≈⟨ ε⁻¹≈ε ⟩
    εᵀ             ∎)

  module Sub = Algebra.Construct.Sub.Group (AbelianGroup.group RowGroup)

  balancedSubgroup : Sub.Subgroup 0ℓ 0ℓ
  balancedSubgroup = record
    { domain = record
        { Carrier = Tx
        ; _≈_     = λ x y → proj₁ x ≈ᴿ proj₁ y
        ; _∙_     = post
        ; ε       = empty
        ; _⁻¹     = reverse
        }
    ; ι = proj₁
    ; ι-monomorphism = record
        { isGroupHomomorphism = record
            { isMonoidHomomorphism = record
                { isMagmaHomomorphism = record
                    { isRelHomomorphism = record { cong = λ p → p }
                    ; homo = λ _ _ → reflᴿ
                    }
                ; ε-homo = reflᴿ
                }
            ; ⁻¹-homo = λ _ → reflᴿ
            }
        ; injective = λ p → p
        }
    }

  TxGroup : Group 0ℓ 0ℓ
  TxGroup = Sub.Subgroup.group balancedSubgroup
