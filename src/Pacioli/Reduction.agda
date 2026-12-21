{-# OPTIONS --safe #-}

module Pacioli.Reduction where

open import Level using (0ℓ; _⊔_)
open import Algebra.Core using (Op₂)
open import Algebra.Bundles using (CommutativeMonoid)
import Algebra.Definitions as Def
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.PropositionalEquality.Core using (_≡_) renaming (refl to ≡-refl)
import Data.Nat.Base as ℕ
import Data.Nat.Properties as ℕ
open import Data.Parity.Base using (Parity)
open import Data.Sum.Base using (inj₁; inj₂)

open import Pacioli.Core

-- The abstract Pacioli construction only needs cancellation. A canonical
-- reduced T-account needs a way to find a common part (meet) and remove
-- a proven subamount (difference). This tier captures exactly that
-- extra structure without baking it into the group completion.

record MeetDifferenceMonoid c ℓ ℓ≤ : Set (Level.suc (c ⊔ ℓ ⊔ ℓ≤)) where
  infix  4 _≤_
  infixl 6 _∸_
  infixl 7 _⊓_

  field
    Amounts : CommutativeMonoid c ℓ

  open CommutativeMonoid Amounts public

  field
    ∙-cancelˡ : Def.LeftCancellative _≈_ _∙_
    _≤_       : Rel Carrier ℓ≤
    _⊓_       : Op₂ Carrier
    _∸_       : Op₂ Carrier

    ⊓≤ˡ : ∀ a b → (a ⊓ b) ≤ a
    ⊓≤ʳ : ∀ a b → (a ⊓ b) ≤ b

    ∸-sound : ∀ {a k} → k ≤ a → (a ∸ k) ∙ k ≈ a
    ∸-meet-zero : ∀ a b → ((a ∸ (a ⊓ b)) ⊓ (b ∸ (a ⊓ b))) ≈ ε

module ReducedPacioli {c ℓ ℓ≤} (MDM : MeetDifferenceMonoid c ℓ ℓ≤) where

  open MeetDifferenceMonoid MDM
  open import Relation.Binary.Reasoning.Setoid setoid

  module P = Pacioli Amounts ∙-cancelˡ

  T : Set c
  T = T-Account Carrier

  common : T → Carrier
  common (a // b) = a ⊓ b

  reduce : T → T
  reduce (a // b) =
    let k = a ⊓ b in
    (a ∸ k) // (b ∸ k)

  polarizedReduce : Parity → T → T
  polarizedReduce p x = reduce (P.polarize p x)

  polarizedReading : Parity → T → Carrier
  polarizedReading p x = debit (polarizedReduce p x)

  reduced-disjoint : ∀ x → (debit (reduce x) ⊓ credit (reduce x)) ≈ ε
  reduced-disjoint (a // b) = ∸-meet-zero a b

  polarizedReduce-disjoint : ∀ p x → (debit (polarizedReduce p x) ⊓ credit (polarizedReduce p x)) ≈ ε
  polarizedReduce-disjoint p x = reduced-disjoint (P.polarize p x)

  reduce-preserves : ∀ x → reduce x P.≈ᵀ x
  reduce-preserves (a // b) =
    let k = a ⊓ b
        a′ = a ∸ k
        b′ = b ∸ k
    in begin
      a′ ∙ b        ≈⟨ ∙-congˡ (sym (∸-sound (⊓≤ʳ a b))) ⟩
      a′ ∙ (b′ ∙ k) ≈⟨ ∙-congˡ (comm b′ k) ⟩
      a′ ∙ (k ∙ b′) ≈⟨ assoc a′ k b′ ⟨
      (a′ ∙ k) ∙ b′ ≈⟨ ∙-congʳ (∸-sound (⊓≤ˡ a b)) ⟩
      a ∙ b′        ∎

  polarizedReduce-preserves : ∀ p x → polarizedReduce p x P.≈ᵀ P.polarize p x
  polarizedReduce-preserves p x = reduce-preserves (P.polarize p x)

ℕ-∸-⊓ : ∀ a b → a ℕ.∸ (a ℕ.⊓ b) ≡ a ℕ.∸ b
ℕ-∸-⊓ a b with ℕ.≤-total a b
... | inj₁ a≤b
  rewrite ℕ.m≤n⇒m⊓n≡m a≤b
        | ℕ.n∸n≡0 a
        | ℕ.m≤n⇒m∸n≡0 a≤b = ≡-refl
... | inj₂ b≤a
  rewrite ℕ.m≥n⇒m⊓n≡n b≤a = ≡-refl

private
  ℕ-reduced-disjoint : ∀ a b → ((a ℕ.∸ (a ℕ.⊓ b)) ℕ.⊓ (b ℕ.∸ (a ℕ.⊓ b))) ≡ 0
  ℕ-reduced-disjoint a b with ℕ.≤-total a b
  ... | inj₁ a≤b
    rewrite ℕ.m≤n⇒m⊓n≡m a≤b
          | ℕ.n∸n≡0 a = ≡-refl
  ... | inj₂ b≤a
    rewrite ℕ.m≥n⇒m⊓n≡n b≤a
          | ℕ.n∸n≡0 b = ℕ.⊓-zeroʳ (a ℕ.∸ b)

ℕ-MeetDifferenceMonoid : MeetDifferenceMonoid 0ℓ 0ℓ 0ℓ
ℕ-MeetDifferenceMonoid = record
  { Amounts       = ℕ.+-0-commutativeMonoid
  ; ∙-cancelˡ     = ℕ.+-cancelˡ-≡
  ; _≤_           = ℕ._≤_
  ; _⊓_           = ℕ._⊓_
  ; _∸_           = ℕ._∸_
  ; ⊓≤ˡ           = ℕ.m⊓n≤m
  ; ⊓≤ʳ           = ℕ.m⊓n≤n
  ; ∸-sound       = ℕ.m∸n+n≡m
  ; ∸-meet-zero   = ℕ-reduced-disjoint
  }
