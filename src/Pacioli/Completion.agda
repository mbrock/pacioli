{-# OPTIONS --safe #-}

module Pacioli.Completion where

open import Algebra.Bundles using (CommutativeMonoid; AbelianGroup)
import Algebra.Definitions as Def
import Algebra.Morphism.Structures as Morphism
import Algebra.Morphism.Construct.Composition as Compose
open import Pacioli.Core

-- The extension is unique relative to a chosen embedding. Both orientations
-- use the same group, and reversal interchanges their extensions.
module Completion {c ℓ v r} (M : CommutativeMonoid c ℓ)
  (cancel : Def.LeftCancellative (CommutativeMonoid._≈_ M) (CommutativeMonoid._∙_ M))
  (A : AbelianGroup v r) where

  module P = Pacioli M cancel
  module M₀ = CommutativeMonoid M
  open AbelianGroup A
  open import Algebra.Properties.AbelianGroup A
    using (∙-cancelʳ; ⁻¹-∙-comm; ⁻¹-anti-homo‿-; ε⁻¹≈ε)
  open import Algebra.Consequences.Setoid setoid using (comm∧assoc⇒middleFour)
  open import Relation.Binary.Reasoning.Setoid setoid
  module Source = Morphism.MonoidMorphisms M₀.rawMonoid rawMonoid
  module Target = Morphism.GroupMorphisms (AbelianGroup.rawGroup P.abelianGroup) rawGroup

  module Extension (f : M₀.Carrier → Carrier) (hom : Source.IsMonoidHomomorphism f) where
    module F = Source.IsMonoidHomomorphism hom

    private
      difference : T-Account M₀.Carrier → Carrier
      difference (a // b) = f a - f b

      restore : ∀ x y z → (x - y) ∙ (y ∙ z) ≈ x ∙ z
      restore x y z = begin
        (x - y) ∙ (y ∙ z)   ≈⟨ assoc x _ _ ⟩
        x ∙ (y ⁻¹ ∙ (y ∙ z)) ≈⟨ ∙-congˡ (assoc _ y z) ⟨
        x ∙ (y ⁻¹ ∙ y ∙ z)   ≈⟨ ∙-congˡ (∙-congʳ (inverseˡ y)) ⟩
        x ∙ (ε ∙ z)          ≈⟨ ∙-congˡ (identityˡ z) ⟩
        x ∙ z                ∎

      difference-cong : ∀ {x y} → x P.≈ᵀ y → difference x ≈ difference y
      difference-cong {a // b} {c // d} eq = ∙-cancelʳ (f b ∙ f d) _ _ (begin
        (f a - f b) ∙ (f b ∙ f d) ≈⟨ restore _ _ _ ⟩
        f a ∙ f d                 ≈⟨ F.homo a d ⟨
        f (a M₀.∙ d)              ≈⟨ F.⟦⟧-cong eq ⟩
        f (c M₀.∙ b)              ≈⟨ F.homo c b ⟩
        f c ∙ f b                 ≈⟨ restore _ _ _ ⟨
        (f c - f d) ∙ (f d ∙ f b) ≈⟨ ∙-congˡ (comm _ _) ⟩
        (f c - f d) ∙ (f b ∙ f d) ∎)

      difference-homo : ∀ x y → difference (x P.∙ᵀ y) ≈ difference x ∙ difference y
      difference-homo (a // b) (c // d) = trans
        (∙-cong (F.homo a c) (trans (⁻¹-cong (F.homo b d)) (sym (⁻¹-∙-comm _ _))))
        (comm∧assoc⇒middleFour ∙-cong comm assoc (f a) (f c) (f b ⁻¹) (f d ⁻¹))

      difference-map : Target.IsGroupHomomorphism difference
      difference-map = record
        { isMonoidHomomorphism = record
          { isMagmaHomomorphism = record
            { isRelHomomorphism = record { cong = difference-cong }
            ; homo = difference-homo }
          ; ε-homo = inverseʳ _ }
        ; ⁻¹-homo = λ { (a // b) → sym (⁻¹-anti-homo‿- (f a) (f b)) } }

    extend : Orientation → T-Account M₀.Carrier → Carrier
    extend p x = difference (P.polarize p x)

    extend-hom : ∀ p → Target.IsGroupHomomorphism (extend p)
    extend-hom p = Compose.isGroupHomomorphism trans
      (P.Auto.IsGroupIsomorphism.isGroupHomomorphism (P.polarize-iso p)) difference-map

    extends : ∀ p a → extend p (P.embed p a) ≈ f a
    extends p a = trans (difference-cong (P.polarize-involutive p (a // M₀.ε)))
      (trans (∙-congˡ (trans (⁻¹-cong F.ε-homo) ε⁻¹≈ε)) (identityʳ _))

    unique : ∀ p g → Target.IsGroupHomomorphism g →
      (∀ a → g (P.embed p a) ≈ f a) → ∀ x → g x ≈ extend p x
    unique p g homG agrees x = trans (G.⟦⟧-cong (P.≈ᵀ-sym (P.polarize-involutive p x)))
      (on-pair (P.polarize p x))
      where
      module G = Target.IsGroupHomomorphism homG
      on-pair : ∀ y → g (P.polarize p y) ≈ difference y
      on-pair (a // b) = trans (G.⟦⟧-cong (P.oriented-decomposition p a b))
        (trans (G.homo (P.embed p a) (P.embed p b P.⁻¹ᵀ))
          (∙-cong (agrees a) (trans (G.⁻¹-homo _) (⁻¹-cong (agrees b)))))
