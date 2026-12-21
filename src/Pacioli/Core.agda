{-# OPTIONS --safe #-}

module Pacioli.Core where

open import Level using (Level)
open import Algebra.Core using (Op₁; Op₂)
open import Algebra.Bundles using (CommutativeMonoid; AbelianGroup)
open import Algebra.Structures using (IsAbelianGroup)
import Algebra.Definitions as Def
import Algebra.Morphism.Structures as Morphism
import Algebra.Morphism.Construct.Composition as Compose
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Definitions using (Reflexive; Symmetric; Transitive)
open import Relation.Binary.Structures using (IsEquivalence)
import Data.Parity.Base as ℙ
open import Data.Parity.Base using (Parity; 0ℙ; 1ℙ)
open import Data.Parity.Base public using ()
  renaming (Parity to Orientation; 0ℙ to DB; 1ℙ to CB)
open import Data.Product.Base using (_,_)

private
  variable
    c : Level

record T-Account (A : Set c) : Set c where
  constructor _//_
  field
    debit  : A
    credit : A

open T-Account public

-- Given a commutative monoid (Amounts, ∙, ε) in which ∙ is left-
-- cancellative, the T-accounts over it form an abelian group.
--
-- Reversal gives inverses without choosing a positive side. For natural
-- amounts, the debit and credit readings give dual isomorphisms to ℤ.

module Pacioli
  {c ℓ} (CM : CommutativeMonoid c ℓ)  (open CommutativeMonoid CM)
  (∙-cancelˡ : Def.LeftCancellative _≈_ _∙_)
  where

  open import Relation.Binary.Reasoning.Setoid setoid
  open import Algebra.Consequences.Setoid setoid
    using (comm∧cancelˡ⇒cancelʳ; comm∧assoc⇒middleFour)

  ∙-cancelʳ : Def.RightCancellative _≈_ _∙_
  ∙-cancelʳ = comm∧cancelˡ⇒cancelʳ comm ∙-cancelˡ

  middleFour : ∀ a b c d → (a ∙ c) ∙ (b ∙ d) ≈ (a ∙ b) ∙ (c ∙ d)
  middleFour a b c d = comm∧assoc⇒middleFour ∙-cong comm assoc a c b d

  infix  4 _≈ᵀ_
  infixl 6 _∙ᵀ_
  infix  8 _⁻¹ᵀ

  _≈ᵀ_ : Rel (T-Account Carrier) ℓ
  (a // b) ≈ᵀ (c // d) = a ∙ d ≈ c ∙ b

  _∙ᵀ_ : Op₂ (T-Account Carrier)
  (a // b) ∙ᵀ (c // d) = (a ∙ c) // (b ∙ d)

  εᵀ : T-Account Carrier
  εᵀ = ε // ε

  _⁻¹ᵀ : Op₁ (T-Account Carrier)
  (a // b) ⁻¹ᵀ = b // a

  polarize : Parity → Op₁ (T-Account Carrier)
  polarize 0ℙ x = x
  polarize 1ℙ x = x ⁻¹ᵀ

  ≈ᵀ-refl : Reflexive _≈ᵀ_
  ≈ᵀ-refl {a // b} = refl

  ≈ᵀ-sym : Symmetric _≈ᵀ_
  ≈ᵀ-sym {a // b} {c // d} = sym

  private
    swap : ∀ a b c → (a ∙ b) ∙ c ≈ (a ∙ c) ∙ b
    swap a b c = begin
      (a ∙ b) ∙ c  ≈⟨ assoc a b c ⟩
      a ∙ (b ∙ c)  ≈⟨ ∙-congˡ (comm b c) ⟩
      a ∙ (c ∙ b)  ≈⟨ assoc a c b ⟨
      (a ∙ c) ∙ b  ∎

  ≈ᵀ-trans : Transitive _≈ᵀ_
  ≈ᵀ-trans {a // b} {c // d} {e // f} ad≈cb cf≈ed =
    ∙-cancelʳ d (a ∙ f) (e ∙ b) (begin
      (a ∙ f) ∙ d  ≈⟨ swap a f d ⟩
      (a ∙ d) ∙ f  ≈⟨ ∙-congʳ ad≈cb ⟩
      (c ∙ b) ∙ f  ≈⟨ swap c b f ⟩
      (c ∙ f) ∙ b  ≈⟨ ∙-congʳ cf≈ed ⟩
      (e ∙ d) ∙ b  ≈⟨ swap e d b ⟩
      (e ∙ b) ∙ d  ∎)

  ≈ᵀ-isEquivalence : IsEquivalence _≈ᵀ_
  ≈ᵀ-isEquivalence = record
    { refl = ≈ᵀ-refl ; sym = ≈ᵀ-sym ; trans = ≈ᵀ-trans }

  ∙ᵀ-cong : ∀ {x y u v} → x ≈ᵀ y → u ≈ᵀ v → (x ∙ᵀ u) ≈ᵀ (y ∙ᵀ v)
  ∙ᵀ-cong {a // b} {a′ // b′} {c // d} {c′ // d′} p q = begin
    (a ∙ c) ∙ (b′ ∙ d′)  ≈⟨ middleFour a b′ c d′ ⟩
    (a ∙ b′) ∙ (c ∙ d′)  ≈⟨ ∙-cong p q ⟩
    (a′ ∙ b) ∙ (c′ ∙ d)  ≈⟨ middleFour a′ c′ b d ⟩
    (a′ ∙ c′) ∙ (b ∙ d)  ∎

  ∙ᵀ-assoc : ∀ x y z → ((x ∙ᵀ y) ∙ᵀ z) ≈ᵀ (x ∙ᵀ (y ∙ᵀ z))
  ∙ᵀ-assoc (a // b) (c // d) (e // f) =
    ∙-cong (assoc a c e) (sym (assoc b d f))

  ∙ᵀ-identityˡ : ∀ x → (εᵀ ∙ᵀ x) ≈ᵀ x
  ∙ᵀ-identityˡ (a // b) = begin
    (ε ∙ a) ∙ b  ≈⟨ ∙-congʳ (identityˡ a) ⟩
    a ∙ b        ≈⟨ ∙-congˡ (identityˡ b) ⟨
    a ∙ (ε ∙ b)  ∎

  ∙ᵀ-identityʳ : ∀ x → (x ∙ᵀ εᵀ) ≈ᵀ x
  ∙ᵀ-identityʳ (a // b) = begin
    (a ∙ ε) ∙ b  ≈⟨ ∙-congʳ (identityʳ a) ⟩
    a ∙ b        ≈⟨ ∙-congˡ (identityʳ b) ⟨
    a ∙ (b ∙ ε)  ∎

  ∙ᵀ-inverseˡ : ∀ x → ((x ⁻¹ᵀ) ∙ᵀ x) ≈ᵀ εᵀ
  ∙ᵀ-inverseˡ (a // b) = begin
    (b ∙ a) ∙ ε  ≈⟨ identityʳ _ ⟩
    b ∙ a        ≈⟨ comm b a ⟩
    a ∙ b        ≈⟨ identityˡ _ ⟨
    ε ∙ (a ∙ b)  ∎

  ∙ᵀ-inverseʳ : ∀ x → (x ∙ᵀ (x ⁻¹ᵀ)) ≈ᵀ εᵀ
  ∙ᵀ-inverseʳ (a // b) = begin
    (a ∙ b) ∙ ε  ≈⟨ identityʳ _ ⟩
    a ∙ b        ≈⟨ comm a b ⟩
    b ∙ a        ≈⟨ identityˡ _ ⟨
    ε ∙ (b ∙ a)  ∎

  ⁻¹ᵀ-cong : ∀ {x y} → x ≈ᵀ y → (x ⁻¹ᵀ) ≈ᵀ (y ⁻¹ᵀ)
  ⁻¹ᵀ-cong {a // b} {c // d} p = begin
    b ∙ c  ≈⟨ comm b c ⟩
    c ∙ b  ≈⟨ p ⟨
    a ∙ d  ≈⟨ comm a d ⟩
    d ∙ a  ∎

  ∙ᵀ-comm : ∀ x y → (x ∙ᵀ y) ≈ᵀ (y ∙ᵀ x)
  ∙ᵀ-comm (a // b) (c // d) = ∙-cong (comm a c) (comm d b)

  polarize-involutive : ∀ p x → polarize p (polarize p x) ≈ᵀ x
  polarize-involutive 0ℙ x        = ≈ᵀ-refl
  polarize-involutive 1ℙ (a // b) = ≈ᵀ-refl

  polarize-action : ∀ p q x → polarize (p ℙ.+ q) x ≈ᵀ polarize p (polarize q x)
  polarize-action 0ℙ q x        = ≈ᵀ-refl
  polarize-action 1ℙ 0ℙ x      = ≈ᵀ-refl
  polarize-action 1ℙ 1ℙ (a // b) = ≈ᵀ-refl

  polarize-hom : ∀ p x y → polarize p (x ∙ᵀ y) ≈ᵀ (polarize p x ∙ᵀ polarize p y)
  polarize-hom 0ℙ x y = ≈ᵀ-refl
  polarize-hom 1ℙ x y = ≈ᵀ-refl

  polarize-credit : ∀ x → polarize 1ℙ x ≈ᵀ (polarize 0ℙ x) ⁻¹ᵀ
  polarize-credit x = ≈ᵀ-refl

  isAbelianGroup : IsAbelianGroup _≈ᵀ_ _∙ᵀ_ εᵀ _⁻¹ᵀ
  isAbelianGroup = record
    { isGroup = record
      { isMonoid = record
        { isSemigroup = record
          { isMagma = record
            { isEquivalence = ≈ᵀ-isEquivalence
            ; ∙-cong        = ∙ᵀ-cong
            }
          ; assoc = ∙ᵀ-assoc
          }
        ; identity = ∙ᵀ-identityˡ , ∙ᵀ-identityʳ
        }
      ; inverse = ∙ᵀ-inverseˡ , ∙ᵀ-inverseʳ
      ; ⁻¹-cong = ⁻¹ᵀ-cong
      }
    ; comm = ∙ᵀ-comm
    }

  abelianGroup : AbelianGroup c ℓ
  abelianGroup = record
    { Carrier = T-Account Carrier
    ; _≈_ = _≈ᵀ_
    ; _∙_ = _∙ᵀ_
    ; ε = εᵀ
    ; _⁻¹ = _⁻¹ᵀ
    ; isAbelianGroup = isAbelianGroup
    }

  module Auto = Morphism.GroupMorphisms
    (AbelianGroup.rawGroup abelianGroup) (AbelianGroup.rawGroup abelianGroup)

  polarize-cong : ∀ p {x y} → x ≈ᵀ y → polarize p x ≈ᵀ polarize p y
  polarize-cong DB eq = eq
  polarize-cong CB eq = ⁻¹ᵀ-cong eq

  polarize-inverse : ∀ p x → polarize p (x ⁻¹ᵀ) ≈ᵀ (polarize p x ⁻¹ᵀ)
  polarize-inverse DB x = ≈ᵀ-refl
  polarize-inverse CB x = ≈ᵀ-refl

  polarize-zero : ∀ p → polarize p εᵀ ≈ᵀ εᵀ
  polarize-zero DB = ≈ᵀ-refl
  polarize-zero CB = ≈ᵀ-refl

  polarize-iso : ∀ p → Auto.IsGroupIsomorphism (polarize p)
  polarize-iso p = record
    { isGroupMonomorphism = record
      { isGroupHomomorphism = record
        { isMonoidHomomorphism = record
          { isMagmaHomomorphism = record
            { isRelHomomorphism = record { cong = polarize-cong p }
            ; homo = polarize-hom p }
          ; ε-homo = polarize-zero p }
        ; ⁻¹-homo = polarize-inverse p }
      ; injective = λ {x} {y} eq → ≈ᵀ-trans (≈ᵀ-sym (polarize-involutive p x))
          (≈ᵀ-trans (polarize-cong p eq) (polarize-involutive p y)) }
    ; surjective = λ x → polarize p x , λ eq →
        ≈ᵀ-trans (polarize-cong p eq) (polarize-involutive p x) }

  embed : Orientation → Carrier → T-Account Carrier
  embed p a = polarize p (a // ε)

  module Entry = Morphism.MonoidMorphisms rawMonoid (AbelianGroup.rawMonoid abelianGroup)

  debit-mono : Entry.IsMonoidMonomorphism (embed DB)
  debit-mono = record
    { isMonoidHomomorphism = record
      { isMagmaHomomorphism = record
        { isRelHomomorphism = record { cong = λ eq → ∙-congʳ eq }
        ; homo = λ a b → ∙-congˡ (identityˡ ε) }
      ; ε-homo = ≈ᵀ-refl }
    ; injective = ∙-cancelʳ ε _ _ }

  embed-mono : ∀ p → Entry.IsMonoidMonomorphism (embed p)
  embed-mono p = Compose.isMonoidMonomorphism ≈ᵀ-trans debit-mono
    (Auto.IsGroupIsomorphism.isMonoidMonomorphism (polarize-iso p))

  decompose : ∀ a b → (a // b) ≈ᵀ (embed DB a ∙ᵀ embed CB b)
  decompose a b = ∙-cong (sym (identityʳ a)) (identityˡ b)

  oriented-decomposition : ∀ p a b →
    polarize p (a // b) ≈ᵀ (embed p a ∙ᵀ (embed p b ⁻¹ᵀ))
  oriented-decomposition DB a b = decompose a b
  oriented-decomposition CB a b = ⁻¹ᵀ-cong (decompose a b)
