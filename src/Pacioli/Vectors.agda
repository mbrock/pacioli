{-# OPTIONS --safe #-}

module Pacioli.Vectors where

open import Level using (0ℓ)
open import Algebra.Core using (Op₂)
open import Algebra.Bundles using (CommutativeMonoid; AbelianGroup)
import Algebra.Definitions as Def
import Algebra.Construct.Pointwise as Pointwise
import Algebra.Morphism.Structures as Morphism
import Algebra.Morphism.Construct.Composition as Compose
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; cong; cong₂)
  renaming (refl to ≡-refl; sym to ≡-sym; trans to ≡-trans)
import Data.Nat.Base as ℕ
open import Data.Nat.Base using (ℕ)
import Data.Nat.Properties as ℕ
import Data.Integer.Base as ℤ
import Data.Integer.Properties as ℤ
import Data.Vec.Base as Vec
open import Data.Vec.Base using (Vec; []; _∷_)
import Data.Vec.Properties as Vecₚ
open import Data.Vec.Functional using (Vector)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_,_; Σ-syntax)

open import Pacioli.Core
open import Pacioli.Integers

-- Ellerman's multidimensional accounting: amounts are vectors of
-- incommensurate non-negative quantities (so many dollars, so many
-- euros, so many tonnes of steel), added componentwise. ℕ is a
-- cancellative commutative monoid under +, and that property is
-- inherited componentwise by Vec.

module NonNegativeVectors (m : ℕ) where

  Amount : Set
  Amount = Vec ℕ m

  single : Fin m → ℕ → Amount
  single i q = (Vec.replicate m 0) Vec.[ i ]≔ q

  infixl 6 _+_
  _+_ : Op₂ Amount
  _+_ = Vec.zipWith ℕ._+_

  Amounts : CommutativeMonoid 0ℓ 0ℓ
  Amounts = record
    { Carrier = Amount
    ; _≈_ = _≡_
    ; _∙_ = _+_
    ; ε   = Vec.replicate m 0
    ; isCommutativeMonoid = record
        { isMonoid = record
          { isSemigroup = record
            { isMagma = record
              { isEquivalence = record
                { refl = ≡-refl
                ; sym = ≡-sym
                ; trans = ≡-trans
                }
              ; ∙-cong = cong₂ _+_
              }
            ; assoc = Vecₚ.zipWith-assoc ℕ.+-assoc
            }
          ; identity =
              Vecₚ.zipWith-identityˡ ℕ.+-identityˡ
            , Vecₚ.zipWith-identityʳ ℕ.+-identityʳ
          }
        ; comm = Vecₚ.zipWith-comm ℕ.+-comm
        }
    }

  +-cancelˡ′ : ∀ {m} → Def.LeftCancellative (_≡_ {A = Vec ℕ m}) (Vec.zipWith ℕ._+_)
  +-cancelˡ′ []       []       []       _  = ≡-refl
  +-cancelˡ′ (x ∷ xs) (y ∷ ys) (z ∷ zs) eq =
    cong₂ _∷_ (ℕ.+-cancelˡ-≡ x y z (cong Vec.head eq))
              (+-cancelˡ′ xs ys zs (cong Vec.tail eq))

  +-cancelˡ : Def.LeftCancellative _≡_ _+_
  +-cancelˡ = +-cancelˡ′

module VectorIntegerReading (m : ℕ) where

  module N = NonNegativeVectors m
  module P = Pacioli N.Amounts N.+-cancelˡ
  module S = ScalarIntegerReading

  T : Set
  T = T-Account N.Amount

  IntVector : Set
  IntVector = Vector ℤ.ℤ m

  IntVectorGroup : AbelianGroup 0ℓ 0ℓ
  IntVectorGroup = Pointwise.abelianGroup (Fin m) ℤ.+-0-abelianGroup

  toℤᵛ : T → IntVector
  toℤᵛ (a // b) i = S.toℤ (Vec.lookup a i // Vec.lookup b i)

  toℤᵛ-cong : ∀ x y → x P.≈ᵀ y → ∀ i → toℤᵛ x i ≡ toℤᵛ y i
  toℤᵛ-cong (a // b) (c // d) p i = S.toℤ-cong
    (Vec.lookup a i // Vec.lookup b i)
    (Vec.lookup c i // Vec.lookup d i)
    (≡-trans
      (≡-sym (Vecₚ.lookup-zipWith ℕ._+_ i a d))
      (≡-trans
        (cong (λ xs → Vec.lookup xs i) p)
        (Vecₚ.lookup-zipWith ℕ._+_ i c b)))

  toℤᵛ-homo : ∀ x y → ∀ i → toℤᵛ (x P.∙ᵀ y) i ≡ toℤᵛ x i ℤ.+ toℤᵛ y i
  toℤᵛ-homo (a // b) (c // d) i = ≡-trans
    (cong₂ (λ x y → S.toℤ (x // y))
      (Vecₚ.lookup-zipWith ℕ._+_ i a c)
      (Vecₚ.lookup-zipWith ℕ._+_ i b d))
    (S.toℤ-homo (Vec.lookup a i // Vec.lookup b i)
                 (Vec.lookup c i // Vec.lookup d i))

  toℤᵛ-ε : ∀ i → toℤᵛ P.εᵀ i ≡ ℤ.0ℤ
  toℤᵛ-ε i = ≡-trans
    (cong₂ (λ x y → S.toℤ (x // y))
      (Vecₚ.lookup-replicate i 0)
      (Vecₚ.lookup-replicate i 0))
    S.toℤ-ε

  toℤᵛ-inverse : ∀ x → ∀ i → toℤᵛ (x P.⁻¹ᵀ) i ≡ ℤ.-_ (toℤᵛ x i)
  toℤᵛ-inverse (a // b) i = S.toℤ-inverse (Vec.lookup a i // Vec.lookup b i)

  module ToℤᵛGroup = Morphism.GroupMorphisms
    (AbelianGroup.rawGroup P.abelianGroup)
    (AbelianGroup.rawGroup IntVectorGroup)

  isToℤᵛGroupHomomorphism : ToℤᵛGroup.IsGroupHomomorphism toℤᵛ
  isToℤᵛGroupHomomorphism = record
    { isMonoidHomomorphism = record
      { isMagmaHomomorphism = record
        { isRelHomomorphism = record { cong = λ {x} {y} → toℤᵛ-cong x y }
        ; homo = toℤᵛ-homo
        }
      ; ε-homo = toℤᵛ-ε
      }
    ; ⁻¹-homo = toℤᵛ-inverse
    }

  fromℤᵛ : IntVector → T
  fromℤᵛ v =
    Vec.tabulate (λ i → debit (S.fromℤ (v i))) //
    Vec.tabulate (λ i → credit (S.fromℤ (v i)))

  fromℤᵛ-cong : ∀ {v w : IntVector} → (∀ i → v i ≡ w i) → fromℤᵛ v ≡ fromℤᵛ w
  fromℤᵛ-cong eq = cong₂ _//_
    (Vecₚ.tabulate-cong λ i → cong (λ z → debit (S.fromℤ z)) (eq i))
    (Vecₚ.tabulate-cong λ i → cong (λ z → credit (S.fromℤ z)) (eq i))

  fromℤᵛ-zero : fromℤᵛ (λ _ → ℤ.0ℤ) ≡ P.εᵀ
  fromℤᵛ-zero = cong₂ _//_ zeros zeros
    where
    zeros : Vec.tabulate (λ _ → 0) ≡ Vec.replicate m 0
    zeros = ≡-trans (Vecₚ.tabulate-cong λ i → ≡-sym (Vecₚ.lookup-replicate i 0))
      (Vecₚ.tabulate∘lookup (Vec.replicate m 0))

  toℤᵛ-fromℤᵛ : ∀ v i → toℤᵛ (fromℤᵛ v) i ≡ v i
  toℤᵛ-fromℤᵛ v i = ≡-trans
    (cong₂ (λ x y → S.toℤ (x // y))
      (Vecₚ.lookup∘tabulate (λ j → debit (S.fromℤ (v j))) i)
      (Vecₚ.lookup∘tabulate (λ j → credit (S.fromℤ (v j))) i))
    (S.toℤ-fromℤ (v i))

  lookup-ext : ∀ {xs ys : Vec ℕ m} →
    (∀ i → Vec.lookup xs i ≡ Vec.lookup ys i) → xs ≡ ys
  lookup-ext {xs = xs} {ys = ys} p = ≡-trans
    (≡-sym (Vecₚ.tabulate∘lookup xs))
    (≡-trans (Vecₚ.tabulate-cong p) (Vecₚ.tabulate∘lookup ys))

  toℤᵛ-injective : ∀ x y → (∀ i → toℤᵛ x i ≡ toℤᵛ y i) → x P.≈ᵀ y
  toℤᵛ-injective (a // b) (c // d) p = lookup-ext λ i → ≡-trans
    (Vecₚ.lookup-zipWith ℕ._+_ i a d)
    (≡-trans
      (S.toℤ-injective
        (Vec.lookup a i // Vec.lookup b i)
        (Vec.lookup c i // Vec.lookup d i)
        (p i))
      (≡-sym (Vecₚ.lookup-zipWith ℕ._+_ i c b)))

  toℤᵛ-surjective :
    ∀ v → Σ[ x ∈ T ] (∀ {z} → z P.≈ᵀ x → ∀ i → toℤᵛ z i ≡ v i)
  toℤᵛ-surjective v = fromℤᵛ v , λ {z} z≈fromℤᵛv i → ≡-trans
    (toℤᵛ-cong z (fromℤᵛ v) z≈fromℤᵛv i)
    (toℤᵛ-fromℤᵛ v i)

  isToℤᵛGroupIsomorphism : ToℤᵛGroup.IsGroupIsomorphism toℤᵛ
  isToℤᵛGroupIsomorphism = record
    { isGroupMonomorphism = record
      { isGroupHomomorphism = isToℤᵛGroupHomomorphism
      ; injective = λ {x} {y} → toℤᵛ-injective x y
      }
    ; surjective = toℤᵛ-surjective
    }

  readVector : Orientation → T → IntVector
  readVector p x = toℤᵛ (P.polarize p x)

  reading-iso : ∀ p → ToℤᵛGroup.IsGroupIsomorphism (readVector p)
  reading-iso p = Compose.isGroupIsomorphism (AbelianGroup.trans IntVectorGroup)
    (P.polarize-iso p) isToℤᵛGroupIsomorphism

  encodeVector : Orientation → IntVector → T
  encodeVector p x = P.polarize p (fromℤᵛ x)

  read-encode : ∀ p x i → readVector p (encodeVector p x) i ≡ x i
  read-encode p x i = ≡-trans
    (toℤᵛ-cong _ _ (P.polarize-involutive p (fromℤᵛ x)) i) (toℤᵛ-fromℤᵛ x i)

  encode-read : ∀ p x → encodeVector p (readVector p x) P.≈ᵀ x
  encode-read p x = ToℤᵛGroup.IsGroupIsomorphism.injective (reading-iso p)
    (read-encode p (readVector p x))
