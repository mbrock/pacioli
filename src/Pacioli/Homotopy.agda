{-# OPTIONS --safe #-}

module Pacioli.Homotopy where

open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; [_]; _++_; map; reverse)
open import Data.List.Properties using (++-assoc; ++-identityʳ; ∷-injective; map-++; unfold-reverse)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (All-resp-↭)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (∃; _×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔; Equivalence)
import Relation.Binary.Construct.Closure.Equivalence as Eq
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_; _◅◅_)
open import Relation.Binary.Construct.Closure.Symmetric using (fwd; bwd)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst₂; sym; trans)
open import Relation.Binary.Structures using (IsEquivalence)
open import Relation.Nullary.Negation.Core using (¬_)
open import Pacioli.Adequacy using (module Continuations)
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

  -- Keep the cut fixed. No deletion may straddle it.
  data Spur : Walk → Walk → Set where
    erase-at : ∀ u e v → Spur (u ++ e ∷ back e ∷ v) (u ++ v)

  Based : Walk → Walk → Set
  Based = Eq.EqClosure Spur

  unpin : Based p q → Free p q
  unpin = Eq.map λ where
    (erase-at u e v) → erase e (u , _ , refl , refl) (v , u , refl , refl)

  open Continuations Edge using (Stable)

  private
    module B = IsEquivalence (Eq.isEquivalence Spur)

    extend : Stable Spur
    extend (erase-at u e v) t rewrite ++-assoc u (e ∷ back e ∷ v) t | ++-assoc u v t =
      erase-at u e (v ++ t)

    prefix : ∀ u → Based p q → Based (u ++ p) (u ++ q)
    prefix [] h = h
    prefix (a ∷ u) h = Eq.gmap (a ∷_) (λ { (erase-at x e y) → erase-at (a ∷ x) e y }) (prefix u h)

  based-stable : Stable Based
  based-stable h t = Eq.gmap (_++ t) (λ s → extend s t) h

  based-forward : ∀ d r → Based (walk d) (walk r) ⇔ (d ≡ r)
  based-forward d r = mk⇔ (λ h → Equivalence.to (all-futures d r) λ t →
    subst₂ Free (sym (map-++ along d t)) (sym (map-++ along r t)) (unpin (based-stable h (walk t))))
    (λ { refl → ε })

  retrace : Walk → Walk
  retrace p = reverse (map back p)

  round-trip : ∀ p → Based (p ++ retrace p) []
  round-trip [] = ε
  round-trip (e ∷ p) rewrite unfold-reverse (back e) (map back p)
    | sym (++-assoc p (retrace p) [ back e ]) =
    prefix [ e ] (based-stable (round-trip p) [ back e ]) ◅◅ Eq.return (erase-at [] e [])

  private
    retract : ∀ u x → Based ((u ++ x) ++ retrace x) u
    retract u x rewrite ++-assoc u x (retrace x) = prefix u (round-trip x) ◅◅ B.reflexive (++-identityʳ u)

  -- Append the way back. This works equally for based paths and for
  -- any coarser stable report, in particular the accounts in Homology.
  cancel-tail : ∀ {R : Walk → Walk → Set} → IsEquivalence R → Stable R →
    (∀ {u v} → Based u v → R u v) → ∀ x {u v} → R (u ++ x) (v ++ x) → R u v
  cancel-tail eq advance forget x {u} {v} h = E.trans (E.sym (forget (retract u x)))
    (E.trans (advance h (retrace x)) (forget (retract v x)))
    where module E = IsEquivalence eq

  -- One seam x suffices to witness a free homotopy. The two routes
  -- round the square now agree up to based homotopy.
  Conjugate : Walk → Walk → Set
  Conjugate p q = ∃ λ x → Based (p ++ x) (x ++ q)

  private
    cancel : ∀ x {u v} → Based (u ++ x) (v ++ x) → Based u v
    cancel = cancel-tail (Eq.isEquivalence Spur) based-stable (λ h → h)

    -- Moving the cut past u adds u to the front of the seam.
    slide : Rotation p q → Conjugate q r → Conjugate p r
    slide {r = r} (u , v , refl , refl) (x , h) = u ++ x , (begin
      (u ++ v) ++ (u ++ x)  ≡⟨ ++-assoc u v (u ++ x) ⟩
      u ++ (v ++ (u ++ x))  ≡⟨ cong (u ++_) (++-assoc v u x) ⟨
      u ++ ((v ++ u) ++ x)  ≈⟨ prefix u h ⟩
      u ++ (x ++ r)         ≡⟨ ++-assoc u x r ⟨
      (u ++ x) ++ r         ∎)
      where open import Relation.Binary.Reasoning.Setoid (Eq.setoid Spur)

    adjust : Based p q → Conjugate q r → Conjugate p r
    adjust h (x , k) = x , based-stable h x ◅◅ k

    seam : Free p q → Conjugate p q
    seam {p} ε = [] , B.reflexive (++-identityʳ p)
    seam (fwd (recut c) ◅ h) = slide c (seam h)
    seam (bwd (recut c) ◅ h) = slide (rot-sym c) (seam h)
    seam (fwd (erase e c d) ◅ h) = slide c (adjust (Eq.return (erase-at [] e _)) (slide d (seam h)))
    seam (bwd (erase e c d) ◅ h) = slide (rot-sym d)
      (adjust (B.sym (Eq.return (erase-at [] e _))) (slide (rot-sym c) (seam h)))

    -- Splice in x and its return, then move the cut past x.
    close : Conjugate p q → Free p q
    close {p} {q} (x , h) = begin
      p                         ≈⟨ unpin (retract p x) ⟨
      (p ++ x) ++ retrace x     ≈⟨ unpin (based-stable h (retrace x)) ⟩
      (x ++ q) ++ retrace x     ≡⟨ ++-assoc x q (retrace x) ⟩
      x ++ (q ++ retrace x)     ≈⟨ Eq.return (recut (x , _ , refl , refl)) ⟩
      (q ++ retrace x) ++ x     ≡⟨ ++-assoc q (retrace x) x ⟩
      q ++ (retrace x ++ x)     ≈⟨ unpin (prefix q back-first) ⟩
      q ++ []                   ≡⟨ ++-identityʳ q ⟩
      q                         ∎
      where
      open import Relation.Binary.Reasoning.Setoid (Eq.setoid Move)
      back-first : Based (retrace x ++ x) []
      back-first = cancel (retrace x) (retract (retrace x) x)

  conjugacy : Free p q ⇔ Conjugate p q
  conjugacy = mk⇔ seam close

  -- At the empty loop, the seam cancels on the right.
  contract : Free p [] → Based p []
  contract h with seam h
  ... | x , eq = cancel x (eq ◅◅ B.reflexive (++-identityʳ x))

  difference : ∀ p q → Free (p ++ retrace q) [] ⇔ Based p q
  difference p q = mk⇔
    (λ h → cancel (retrace q) (contract h ◅◅ B.sym (round-trip q)))
    (λ h → unpin (based-stable h (retrace q) ◅◅ round-trip q))

  -- For signed histories, appending the way back from q pins the cut.
  signed-futures : ∀ p q → (∀ t → Free (p ++ t) (q ++ t)) ⇔ Based p q
  signed-futures p q = mk⇔
    (λ agree → Equivalence.to (difference p q) (agree (retrace q) ◅◅ unpin (round-trip q)))
    (λ h t → unpin (based-stable h t))
