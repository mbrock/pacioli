{-# OPTIONS --safe #-}

module Pacioli.Homotopy where

open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; [_]; _++_; map)
open import Data.List.Properties using (++-identityʳ; ∷-injective; map-++)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (All-resp-↭)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (∃; _×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔; Equivalence)
import Relation.Binary.Construct.Closure.Equivalence as Eq
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_; _◅◅_)
open import Relation.Binary.Construct.Closure.Symmetric using (fwd; bwd)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst₂; trans)
open import Relation.Nullary.Negation.Core using (¬_)
open import Pacioli.Period

private
  map-rotation : ∀ {A B : Set} (f : A → B) {x y} →
    Period.Rotation A x y → Period.Rotation B (map f x) (map f y)
  map-rotation f (u , v , refl , refl) = map f u , map f v , map-++ f u v , map-++ f v u

-- Edge paths on one vertex with an oriented loop for each letter.
module Homotopy (A : Set) where
  data Edge : Set where
    along against : A → Edge

  back : Edge → Edge
  back (along a) = against a
  back (against a) = along a

  involutive : ∀ e → back (back e) ≡ e
  involutive (along _) = refl
  involutive (against _) = refl

  Walk = List Edge

  walk : List A → Walk
  walk = map along

  open Period Edge
  module W = Period A

  private variable p q r : Walk

  -- Cut anywhere on the circle, optionally erase one immediate return,
  -- and leave the cut anywhere. Traversing a move backwards inserts a spur.
  data Move (p q : Walk) : Set where
    recut : Rotation p q → Move p q
    erase : ∀ e {xs} → Rotation p (e ∷ back e ∷ xs) → Rotation xs q → Move p q

  Free : Walk → Walk → Set
  Free = Eq.EqClosure Move

  private
    change-cut : Rotation p q → Move q r → Move p r
    change-cut c (recut d) = recut (rot-trans c d)
    change-cut c (erase e d h) = erase e (rot-trans c d) h

    Join : Walk → Walk → Set
    Join p q = ∃ λ r → Move p r × Move q r

    meet : Rotation p q → Join p q
    meet c = _ , recut c , recut rot-refl

    -- In e (back e) e the two deletions leave the same e at different cuts.
    shared-edge : ∀ e f x y → f ∷ back f ∷ y ≡ back e ∷ (x ++ [ e ]) → Rotation x y
    shared-edge e f x y eq with ∷-injective eq
    ... | refl , rest rewrite involutive e = peel [ e ] x y rest

    -- Look at the arcs separating the two proposed deletions. An empty
    -- arc means the same deletion, a singleton means an overlap. Otherwise
    -- each deletion is still possible after doing the other one.
    pair : ∀ e f x y → Rotation (e ∷ back e ∷ x) (f ∷ back f ∷ y) → Join x y
    pair e f x y ([] , _ , refl , eq) with trans eq (++-identityʳ (e ∷ back e ∷ x))
    ... | refl = meet rot-refl
    pair e f x y (_ , [] , eq , refl) with trans eq (++-identityʳ (f ∷ back f ∷ y))
    ... | refl = meet rot-refl
    pair e f x y (_ ∷ [] , _ , refl , eq) = meet (shared-edge e f x y eq)
    pair e f x y (_ , _ ∷ [] , eq , refl) = meet (rot-sym (shared-edge f e y x eq))
    pair e f _ _ ((_ ∷ _ ∷ u) , (_ ∷ _ ∷ v) , refl , refl) = u ++ v ,
      erase f (u , (f ∷ back f ∷ v) , refl , refl) (v , u , refl , refl) ,
      erase e (v , (e ∷ back e ∷ u) , refl , refl) rot-refl

    diamond : Move p q → Move p r → Join q r
    diamond (recut a) n = _ , change-cut (rot-sym a) n , recut rot-refl
    diamond m (recut b) = _ , recut rot-refl , change-cut (rot-sym b) m
    diamond (erase e a b) (erase f c d) with pair e f _ _ (rot-trans (rot-sym a) c)
    ... | z , m , n = z , change-cut (rot-sym b) m , change-cut (rot-sym d) n

    strip : Move p q → Star Move p r → ∃ λ z → Star Move q z × Move r z
    strip m ε = _ , ε , m
    strip m (n ◅ ns) with diamond m n
    ... | _ , a , b with strip b ns
    ...   | z , path , c = z , a ◅ path , c

  -- Replace an arbitrary zigzag, including insertions, by two paths
  -- that only ever recut or shorten the walk.
  common-reduct : Free p q → ∃ λ z → Star Move p z × Star Move q z
  common-reduct ε = _ , ε , ε
  common-reduct (fwd m ◅ rest) with common-reduct rest
  ... | z , left , right = z , m ◅ left , right
  common-reduct (bwd m ◅ rest) with common-reduct rest
  ... | _ , left , right with strip m left
  ...   | z , path , n = z , path , right ◅◅ (n ◅ ε)

  Reduced : Walk → Set
  Reduced p = ∀ e {xs} → ¬ Rotation p (e ∷ back e ∷ xs)

  private
    only-cuts : Reduced p → Star Move p q → Rotation p q
    only-cuts clean ε = rot-refl
    only-cuts clean (recut c ◅ rest) = rot-trans c
      (only-cuts (λ e d → clean e (rot-trans c d)) rest)
    only-cuts clean (erase e c _ ◅ _) = ⊥-elim (clean e c)

  classification : Reduced p → Reduced q → Free p q ⇔ Rotation p q
  classification {p} {q} left right = mk⇔ classify (λ c → Eq.return (recut c))
    where
    classify : Free p q → Rotation p q
    classify h with common-reduct h
    ... | _ , a , b = rot-trans (only-cuts left a) (rot-sym (only-cuts right b))

  private
    data Forward : Edge → Set where
      forward : ∀ a → Forward (along a)

    positive : ∀ d → All Forward (walk d)
    positive [] = []
    positive (a ∷ d) = forward a ∷ positive d

    letter : Edge → A
    letter (along a) = a
    letter (against a) = a

    letters : ∀ d → map letter (walk d) ≡ d
    letters [] = refl
    letters (a ∷ d) = cong (a ∷_) (letters d)

  reduced : ∀ d → Reduced (walk d)
  reduced d e c with All-resp-↭ (rot-perm c) (positive d)
  ... | forward _ ∷ () ∷ _

  -- Even a homotopy that travels backwards can be realised by a single
  -- forward FIFO period when its two boundaries travel forwards.
  free-period : ∀ d r → W.Loop d r ⇔ Free (walk d) (walk r)
  free-period d r = mk⇔
    (λ loop → Eq.return (recut (map-rotation along (to loop))))
    (λ h → from (subst₂ W.Rotation (letters d) (letters r) (map-rotation letter (classify h))))
    where
    open Equivalence (W.cyclic d r)
    classify = Equivalence.to (classification (reduced d) (reduced r))

  -- A running account that can still answer every circular question
  -- about a forward history cannot forget even the starting point.
  all-futures : ∀ d r → (∀ t → Free (walk (d ++ t)) (walk (r ++ t))) ⇔ (d ≡ r)
  all-futures d r = mk⇔
    (λ agree → W.pin-cut {d} {r} (Equivalence.to (W.cyclic _ _)
      (Equivalence.from (free-period _ _) (agree d))))
    (λ { refl t → ε })
