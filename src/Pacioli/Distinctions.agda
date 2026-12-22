{-# OPTIONS --safe #-}

module Pacioli.Distinctions where

open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (∃; _×_; _,_; proj₁)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (_⇔_; mk⇔; Equivalence)
import Relation.Binary.Construct.Closure.Equivalence as Eq
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_)
open import Relation.Binary.Construct.Closure.Symmetric using (fwd; bwd)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; _≢_; refl; sym; trans; subst)
open import Relation.Nullary.Decidable.Core using (yes; no; decidable-stable)
open import Relation.Nullary.Negation.Core using (¬_)

-- A column is a predicate on X. Identical rows give a partition of X.
-- We can decide each cell without being able to enumerate either axis.
module Questions {X Test : Set} (_⊢_ : X → Test → Set) (check : Decidable _⊢_) where

  SameAnswers : X → X → Set
  SameAnswers a b = ∀ u → (a ⊢ u) ⇔ (b ⊢ u)

  infix 4 _#_
  _#_ : X → X → Set
  a # b = ∃ λ u → ((a ⊢ u) × ¬ (b ⊢ u)) ⊎ ((b ⊢ u) × ¬ (a ⊢ u))

  distinct : ∀ {a b} → a # b → a ≢ b
  distinct (_ , inj₁ (p , n)) refl = n p
  distinct (_ , inj₂ (p , n)) refl = n p

  agreement : ∀ a b → SameAnswers a b ⇔ (¬ (a # b))
  agreement a b = mk⇔
    (λ { same (u , inj₁ (p , n)) → n (Equivalence.to (same u) p)
       ; same (u , inj₂ (p , n)) → n (Equivalence.from (same u) p) })
    (λ none u → mk⇔
      (λ p → decidable-stable (check b u) λ n → none (u , inj₁ (p , n)))
      (λ p → decidable-stable (check a u) λ n → none (u , inj₂ (p , n))))

  module Audit {Record : Set} (save : X → Record) where

    Adequate KeepsDits : Set
    Adequate = ∀ a b → save a ≡ save b → SameAnswers a b
    KeepsDits = ∀ a b → a # b → save a ≢ save b

    refinement : Adequate ⇔ KeepsDits
    refinement = mk⇔
      (λ good a b apart eq → Equivalence.to (agreement a b) (good a b eq) apart)
      (λ keeps a b eq → Equivalence.from (agreement a b) λ apart → keeps a b apart eq)

    -- Ellerman's implication: required answers ⇒ proposed record.
    -- Draw an edge for each distinction lost by the record.
    Lost : X → X → Set
    Lost a b = save a ≡ save b × a # b

    Implication : X → X → Set
    Implication = Eq.EqClosure Lost

    Discrete : Set
    Discrete = ∀ a b → Implication a b → a ≡ b

    implication : Adequate ⇔ Discrete
    implication = mk⇔
      (λ good a b → Eq.fold {R = Lost} ≡.isEquivalence λ { {x} {y} (eq , apart) →
        ⊥-elim (Equivalence.to refinement good x y apart eq) })
      (λ split → Equivalence.from refinement λ a b apart eq →
        distinct {a} {b} apart (split a b (Eq.return (eq , apart))))

    Ambiguous : Record → Set
    Ambiguous r = ∃ λ u → (∃ λ a → save a ≡ r × (a ⊢ u)) × (∃ λ b → save b ≡ r × ¬ (b ⊢ u))

    private
      record-eq : ∀ {a b} → Implication a b → save a ≡ save b
      record-eq = Eq.gfold ≡.isEquivalence save proj₁

      conflict : ∀ {a b} → Lost a b → Ambiguous (save a)
      conflict {a} {b} (eq , u , inj₁ (p , n)) = u , (a , refl , p) , b , sym eq , n
      conflict {a} {b} (eq , u , inj₂ (p , n)) = u , (b , sym eq , p) , a , refl , n

    -- One test suffices to connect the whole ambiguous block. If a and b
    -- agree on it, go via a third member giving the opposite answer.
    bridge : ∀ {a b} → save a ≡ save b → Ambiguous (save a) → Implication a b
    bridge {a} {b} eq (u , (x , ex , p) , y , ey , n) with check a u | check b u
    ... | yes l | no r  = Eq.return (eq , u , inj₁ (l , r))
    ... | no l  | yes r = Eq.return (eq , u , inj₂ (r , l))
    ... | yes l | yes r = Eq.transitive Lost {j = y}
      (Eq.return (sym ey , u , inj₁ (l , n))) (Eq.return (trans ey eq , u , inj₂ (r , n)))
    ... | no l  | no r  = Eq.transitive Lost {j = x}
      (Eq.return (sym ex , u , inj₂ (p , l))) (Eq.return (trans ex eq , u , inj₁ (p , r)))

    -- The graph definition gives exactly the block rule: split the good
    -- blocks into singletons and leave every witnessed bad block intact.
    blocks : ∀ a b → Implication a b ⇔ ((a ≡ b) ⊎ (save a ≡ save b × Ambiguous (save a)))
    blocks a b = mk⇔
      (λ { ε → inj₁ refl
         ; path@(fwd edge ◅ _) → inj₂ (record-eq path , conflict edge)
         ; path@(bwd edge ◅ _) → inj₂ (record-eq path , subst Ambiguous (proj₁ edge) (conflict edge)) })
      (λ { (inj₁ refl) → ε ; (inj₂ (eq , bad)) → bridge eq bad })
