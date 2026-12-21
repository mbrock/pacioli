{-# OPTIONS --safe #-}

module Pacioli.Integers where

open import Algebra.Bundles using (AbelianGroup)
import Algebra.Morphism.Structures as Morphism
import Algebra.Morphism.Construct.Composition as Compose
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; cong; cong₂)
  renaming (refl to ≡-refl; sym to ≡-sym; trans to ≡-trans)
import Data.Nat.Base as ℕ
open import Data.Nat.Base using (ℕ)
import Data.Nat.Properties as ℕ
import Data.Parity.Base as ℙ
open import Data.Parity.Base using (Parity; 0ℙ; 1ℙ)
import Data.Integer.Base as ℤ
import Data.Integer.Properties as ℤ
import Data.Integer.Tactic.RingSolver as ℤRing
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (_,_; Σ-syntax)

open import Pacioli.Core
open import Pacioli.Completion
open import Pacioli.Reduction

module ScalarIntegerReading where

  module P = Pacioli ℕ.+-0-commutativeMonoid ℕ.+-cancelˡ-≡
  module R = ReducedPacioli ℕ-MeetDifferenceMonoid

  T : Set
  T = T-Account ℕ

  signedMagnitude : Parity → ℕ → ℤ.ℤ
  signedMagnitude p n = ℤ._◃_ (ℙ.toSign p) n

  toℤ : T → ℤ.ℤ
  toℤ x with ℕ.≤-total (debit x) (credit x)
  ... | inj₁ _ = signedMagnitude 1ℙ (R.polarizedReading 1ℙ x)
  ... | inj₂ _ = signedMagnitude 0ℙ (R.polarizedReading 0ℙ x)

  toℤ-⊖ : ∀ a b → toℤ (a // b) ≡ ℤ._⊖_ a b
  toℤ-⊖ a b with ℕ.≤-total a b
  ... | inj₁ a≤b = ≡-trans
    (cong (ℤ._◃_ (ℙ.toSign 1ℙ)) (ℕ-∸-⊓ b a))
    (≡-trans
      (ℤ.-◃n≡-n (b ℕ.∸ a))
      (≡-sym (ℤ.⊖-≤ a≤b)))
  ... | inj₂ b≤a = ≡-trans
    (cong (ℤ._◃_ (ℙ.toSign 0ℙ)) (ℕ-∸-⊓ a b))
    (≡-trans
      (ℤ.+◃n≡+n (a ℕ.∸ b))
      (≡-sym (ℤ.⊖-≥ b≤a)))

  toℤ-diff : ∀ a b → toℤ (a // b) ≡ (ℤ.+ a) ℤ.- (ℤ.+ b)
  toℤ-diff a b = ≡-trans (toℤ-⊖ a b) (≡-sym (ℤ.[+m]-[+n]≡m⊖n a b))

  integer-diff-homo : ∀ i j k l →
    (i ℤ.+ k) ℤ.- (j ℤ.+ l) ≡ ((i ℤ.- j) ℤ.+ (k ℤ.- l))
  integer-diff-homo = ℤRing.solve-∀

  nat-diff-homo : ∀ a b c d →
    (ℤ.+ (a ℕ.+ c)) ℤ.- (ℤ.+ (b ℕ.+ d))
      ≡ (((ℤ.+ a) ℤ.- (ℤ.+ b)) ℤ.+ ((ℤ.+ c) ℤ.- (ℤ.+ d)))
  nat-diff-homo a b c d = ≡-trans
    (cong₂ ℤ._-_ (ℤ.pos-+ a c) (ℤ.pos-+ b d))
    (integer-diff-homo (ℤ.+ a) (ℤ.+ b) (ℤ.+ c) (ℤ.+ d))

  toℤ-homo : ∀ x y → toℤ (x P.∙ᵀ y) ≡ toℤ x ℤ.+ toℤ y
  toℤ-homo (a // b) (c // d) = ≡-trans
    (toℤ-diff (a ℕ.+ c) (b ℕ.+ d))
    (≡-trans
      (nat-diff-homo a b c d)
      (cong₂ ℤ._+_ (≡-sym (toℤ-diff a b)) (≡-sym (toℤ-diff c d))))

  add-right-diff : ∀ a b k →
    (ℤ.+ (a ℕ.+ k)) ℤ.- (ℤ.+ (b ℕ.+ k)) ≡ (ℤ.+ a) ℤ.- (ℤ.+ b)
  add-right-diff a b k = ≡-trans
    (ℤ.[+m]-[+n]≡m⊖n (a ℕ.+ k) (b ℕ.+ k))
    (≡-trans
      (cong₂ ℤ._⊖_ (ℕ.+-comm a k) (ℕ.+-comm b k))
      (≡-trans
        (ℤ.+-cancelˡ-⊖ k a b)
        (≡-sym (ℤ.[+m]-[+n]≡m⊖n a b))))

  cross-diff : ∀ a b c d →
    a ℕ.+ d ≡ c ℕ.+ b →
    (ℤ.+ a) ℤ.- (ℤ.+ b) ≡ (ℤ.+ c) ℤ.- (ℤ.+ d)
  cross-diff a b c d p = ≡-trans
    (≡-sym (add-right-diff a b d))
    (≡-trans
      (cong₂ ℤ._-_ (cong ℤ.+_ p) (cong ℤ.+_ (ℕ.+-comm b d)))
      (add-right-diff c d b))

  toℤ-cong : ∀ x y → x P.≈ᵀ y → toℤ x ≡ toℤ y
  toℤ-cong (a // b) (c // d) p = ≡-trans
    (toℤ-diff a b)
    (≡-trans
      (cross-diff a b c d p)
      (≡-sym (toℤ-diff c d)))

  toℤ-ε : toℤ P.εᵀ ≡ ℤ.0ℤ
  toℤ-ε = ≡-trans (toℤ-⊖ 0 0) (ℤ.n⊖n≡0 0)

  toℤ-inverse : ∀ x → toℤ (x P.⁻¹ᵀ) ≡ ℤ.-_ (toℤ x)
  toℤ-inverse (a // b) = ≡-trans
    (toℤ-⊖ b a)
    (≡-trans
      (ℤ.⊖-swap b a)
      (cong ℤ.-_ (≡-sym (toℤ-⊖ a b))))

  module ToℤGroup = Morphism.GroupMorphisms
    (AbelianGroup.rawGroup P.abelianGroup)
    (AbelianGroup.rawGroup ℤ.+-0-abelianGroup)

  isToℤGroupHomomorphism : ToℤGroup.IsGroupHomomorphism toℤ
  isToℤGroupHomomorphism = record
    { isMonoidHomomorphism = record
      { isMagmaHomomorphism = record
        { isRelHomomorphism = record { cong = λ {x} {y} → toℤ-cong x y }
        ; homo = toℤ-homo
        }
      ; ε-homo = toℤ-ε
      }
    ; ⁻¹-homo = toℤ-inverse
    }

  fromℤ : ℤ.ℤ → T
  fromℤ (ℤ.+ n)      = n // 0
  fromℤ ℤ.-[1+ n ] = 0 // ℕ.suc n

  toℤ-fromℤ : ∀ i → toℤ (fromℤ i) ≡ i
  toℤ-fromℤ (ℤ.+ n)      = toℤ-⊖ n 0
  toℤ-fromℤ ℤ.-[1+ n ] = toℤ-⊖ 0 (ℕ.suc n)

  integer-diff-crossˡ : ∀ i j l → (i ℤ.- j) ℤ.+ (j ℤ.+ l) ≡ i ℤ.+ l
  integer-diff-crossˡ = ℤRing.solve-∀

  integer-diff-crossʳ : ∀ k l j → (k ℤ.- l) ℤ.+ (j ℤ.+ l) ≡ k ℤ.+ j
  integer-diff-crossʳ = ℤRing.solve-∀

  integer-diff-cross : ∀ i j k l →
    i ℤ.- j ≡ k ℤ.- l → i ℤ.+ l ≡ k ℤ.+ j
  integer-diff-cross i j k l p = ≡-trans
    (≡-sym (integer-diff-crossˡ i j l))
    (≡-trans
      (cong (λ x → x ℤ.+ (j ℤ.+ l)) p)
      (integer-diff-crossʳ k l j))

  nat-diff-cross : ∀ a b c d →
    (ℤ.+ a) ℤ.- (ℤ.+ b) ≡ (ℤ.+ c) ℤ.- (ℤ.+ d) →
    a ℕ.+ d ≡ c ℕ.+ b
  nat-diff-cross a b c d p = ℤ.+-injective (≡-trans
    (ℤ.pos-+ a d)
    (≡-trans
      (integer-diff-cross (ℤ.+ a) (ℤ.+ b) (ℤ.+ c) (ℤ.+ d) p)
      (≡-sym (ℤ.pos-+ c b))))

  toℤ-injective : ∀ x y → toℤ x ≡ toℤ y → x P.≈ᵀ y
  toℤ-injective (a // b) (c // d) p = nat-diff-cross a b c d (≡-trans
    (≡-sym (toℤ-diff a b))
    (≡-trans p (toℤ-diff c d)))

  toℤ-surjective : ∀ i → Σ[ x ∈ T ] (∀ {z} → z P.≈ᵀ x → toℤ z ≡ i)
  toℤ-surjective i = fromℤ i , λ {z} z≈fromℤᵢ → ≡-trans
    (toℤ-cong z (fromℤ i) z≈fromℤᵢ)
    (toℤ-fromℤ i)

  isToℤGroupIsomorphism : ToℤGroup.IsGroupIsomorphism toℤ
  isToℤGroupIsomorphism = record
    { isGroupMonomorphism = record
      { isGroupHomomorphism = isToℤGroupHomomorphism
      ; injective = λ {x} {y} → toℤ-injective x y
      }
    ; surjective = toℤ-surjective
    }

  readℤ : Orientation → T → ℤ.ℤ
  readℤ p x = toℤ (P.polarize p x)

  reading-iso : ∀ p → ToℤGroup.IsGroupIsomorphism (readℤ p)
  reading-iso p = Compose.isGroupIsomorphism ≡-trans (P.polarize-iso p) isToℤGroupIsomorphism

  module C = Completion ℕ.+-0-commutativeMonoid ℕ.+-cancelˡ-≡ ℤ.+-0-abelianGroup

  inclusion : C.Source.IsMonoidHomomorphism (ℤ.+_)
  inclusion = record
    { isMagmaHomomorphism = record
      { isRelHomomorphism = record { cong = cong (ℤ.+_) }
      ; homo = ℤ.pos-+ }
    ; ε-homo = ≡-refl }

  module Signed = C.Extension (ℤ.+_) inclusion

  reading-extends : ∀ p a → readℤ p (P.embed p a) ≡ ℤ.+ a
  reading-extends p a = ≡-trans
    (toℤ-cong _ (a // 0) (P.polarize-involutive p (a // 0))) (toℤ-fromℤ (ℤ.+ a))

  reading-universal : ∀ p x → readℤ p x ≡ Signed.extend p x
  reading-universal p = Signed.unique p (readℤ p)
    (ToℤGroup.IsGroupIsomorphism.isGroupHomomorphism (reading-iso p)) (reading-extends p)
