{-# OPTIONS --safe #-}

module Pacioli.Homology where

open import Algebra.Bundles using (AbelianGroup)
open import Data.List.Base using (List; []; _∷_; [_]; _++_; map)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.List.Relation.Binary.Permutation.Propositional as Perm
  using (_↭_; ↭-sym; ↭-trans; ↭-reflexive)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using (++-commutativeMonoid; drop-∷; ++-comm; shift; map⁺)
open import Data.Product.Base using (_,_)
open import Function.Bundles using (_⇔_; mk⇔)
import Relation.Binary.Construct.Closure.Equivalence as Eq
import Relation.Binary.Construct.On as On
open import Relation.Binary.Structures using (IsEquivalence)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; cong; sym; subst₂)
open import Pacioli.Core
open import Pacioli.Adequacy
open import Pacioli.Custody
open import Pacioli.Period
open import Pacioli.Homotopy

module Homology (A : Set) where
  open Homotopy A
  open Period Edge
  open Custody A using (Flow; received; delivered; fifo)

  -- Amounts are bags: keep the letters but allow arbitrary permutations.
  Bags = ++-commutativeMonoid {A = A}

  cancel : ∀ (x y z : List A) → x ++ y ↭ x ++ z → y ↭ z
  cancel [] y z eq = eq
  cancel (_ ∷ x) y z eq = cancel x y z (drop-∷ eq)

  module H = Pacioli Bags cancel
  open H using (_∙ᵀ_; _≈ᵀ_; εᵀ)

  -- The balance equation now holds commodity by commodity.
  balance : ∀ {x y} (f : Flow x y) → (received f // delivered f) ≈ᵀ (y // x)
  balance {x} {y} f = ↭-trans (++-comm (received f) x)
    (↭-trans (↭-reflexive (fifo f)) (++-comm (delivered f) y))

  post : Edge → T-Account (List A)
  post (along a)   = H.embed DB [ a ]
  post (against a) = H.embed CB [ a ]

  winding : Walk → T-Account (List A)
  winding [] = εᵀ
  winding (e ∷ p) = post e ∙ᵀ winding p

  winding-++ : ∀ p q → winding (p ++ q) ≡ winding p ∙ᵀ winding q
  winding-++ [] q = refl
  winding-++ (along a ∷ p) q = cong (post (along a) ∙ᵀ_) (winding-++ p q)
  winding-++ (against a ∷ p) q = cong (post (against a) ∙ᵀ_) (winding-++ p q)

  Homologous : Walk → Walk → Set
  Homologous p q = winding p ≈ᵀ winding q

  private variable p q : Walk

  private
    recut-sound : Rotation p q → Homologous p q
    recut-sound (u , v , refl , refl) rewrite winding-++ u v | winding-++ v u =
      H.∙ᵀ-comm (winding u) (winding v)

    -- A spur posts the same letter on both sides, in either order.
    spur : ∀ e p → Homologous (e ∷ back e ∷ p) p
    spur (along a) p = ↭-sym (shift a (debit (winding p)) (credit (winding p)))
    spur (against a) p = ↭-sym (shift a (debit (winding p)) (credit (winding p)))

    sound : Move p q → Homologous p q
    sound (recut c) = recut-sound c
    sound {p} {q} (erase e {xs} c d) = begin
      winding p                   ≈⟨ recut-sound c ⟩
      winding (e ∷ back e ∷ xs)   ≈⟨ spur e xs ⟩
      winding xs                  ≈⟨ recut-sound d ⟩
      winding q                   ∎
      where open import Relation.Binary.Reasoning.Setoid (AbelianGroup.setoid H.abelianGroup)

  invariant : Free p q → Homologous p q
  invariant = Eq.gfold H.≈ᵀ-isEquivalence winding sound

  -- Every T-account occurs, even before passing to group equality.
  realise : ∀ d c → winding (walk d ++ map against c) ≡ (d // c)
  realise [] [] = refl
  realise [] (a ∷ c) = cong (post (against a) ∙ᵀ_) (realise [] c)
  realise (a ∷ d) c = cong (post (along a) ∙ᵀ_) (realise d c)

  forward : ∀ d → winding (walk d) ≡ (d // [])
  forward d = ≡.trans (cong winding (sym (++-identityʳ (walk d)))) (realise d [])

  quantities : ∀ d r → Homologous (walk d) (walk r) ⇔ (d ↭ r)
  quantities d r rewrite forward d | forward r | ++-identityʳ d | ++-identityʳ r =
    mk⇔ (λ p → p) (λ p → p)

  open Futures winding using (Stable)

  equivalence : IsEquivalence Homologous
  equivalence = On.isEquivalence winding H.≈ᵀ-isEquivalence

  stable : Stable Homologous
  stable {p} {q} eq t rewrite winding-++ p t | winding-++ q t =
    H.∙ᵀ-cong {winding p} {winding q} {winding t} {winding t} eq (H.≈ᵀ-refl {winding t})

  -- The finest equivalence that forgets free homotopies and lets us
  -- append more history. No algebraic structure on reports is assumed.
  finest : ∀ {R : Walk → Walk → Set} → IsEquivalence R → Stable R →
    (∀ {u v} → Free u v → R u v) → ∀ {p q} → Homologous p q → R p q
  finest {R} eq advance forget {p} {q} same = cancel-right (walk (cp ++ cq)) (begin
    p ++ walk (cp ++ cq)  ≈⟨ clear p cq ⟩
    walk (dp ++ cq)       ≈⟨ perm (map⁺ along same) ⟩
    walk (dq ++ cp)       ≈⟨ clear q cp ⟨
    q ++ walk (cq ++ cp)  ≈⟨ prepend q (perm (map⁺ along (++-comm cq cp))) ⟩
    q ++ walk (cp ++ cq)  ∎)
    where
    module E = IsEquivalence eq
    open import Relation.Binary.Reasoning.Setoid (record { isEquivalence = eq })

    dp = debit (winding p)
    cp = credit (winding p)
    dq = debit (winding q)
    cq = credit (winding q)

    cut : ∀ u v → R (u ++ v) (v ++ u)
    cut u v = forget (Eq.return (recut (u , v , refl , refl)))

    -- A cut moves a prefix to the end, where stability applies.
    prepend : ∀ w {u v} → R u v → R (w ++ u) (w ++ v)
    prepend w {u} {v} h = E.trans (cut w u) (E.trans (advance h w) (cut v w))

    perm : ∀ {u v} → u ↭ v → R u v
    perm Perm.refl = E.refl
    perm (Perm.prep e π) = prepend [ e ] (perm π)
    perm (Perm.swap e f π) = E.trans (advance (cut [ e ] [ f ]) _) (prepend (f ∷ e ∷ []) (perm π))
    perm (Perm.trans π ρ) = E.trans (perm π) (perm ρ)

    -- Pay every backwards letter with a forwards one. Extras pass through.
    clear : ∀ u xs → R (u ++ walk (credit (winding u) ++ xs)) (walk (debit (winding u) ++ xs))
    clear [] xs = E.refl
    clear (along a ∷ u) xs = prepend [ along a ] (clear u xs)
    clear (against a ∷ u) xs = E.trans
      (prepend [ against a ] (perm (shift (along a) u (walk (credit (winding u) ++ xs)))))
      (E.trans (forget (Eq.return (erase (against a) rot-refl rot-refl))) (clear u xs))

    -- Append the inverse of the last letter, then erase the pair.
    undo : ∀ u e → R ((u ++ [ e ]) ++ [ back e ]) u
    undo u e = forget (Eq.return (erase e
      (u , (e ∷ back e ∷ []) , ++-assoc u [ e ] [ back e ] , refl) rot-refl))

    cancel-right : ∀ t {u v} → R (u ++ t) (v ++ t) → R u v
    cancel-right [] {u} {v} h rewrite ++-identityʳ u | ++-identityʳ v = h
    cancel-right (e ∷ t) {u} {v} h = E.trans (E.sym (undo u e))
      (E.trans (advance (cancel-right t rest) [ back e ]) (undo v e))
      where rest = subst₂ R (sym (++-assoc u [ e ] t)) (sym (++-assoc v [ e ] t)) h

module Circuits where
  open import Data.Char.Base using (Char)
  open import Data.Char.Properties using (_≟_)
  open import Data.Maybe.Base using (Maybe; just; nothing)
  open import Data.Product.Base using (proj₁)
  open import Data.String.Base using (String; toList; fromList)
  open import Data.Unit.Base using (tt)
  open import Function.Bundles using (Equivalence)
  open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_)
  open import Relation.Binary.Construct.Closure.Symmetric using (fwd; bwd)
  open import Relation.Nullary.Decidable.Core using (yes; no; toWitnessFalse)
  open import Relation.Nullary.Negation.Core using (¬_)
  open Period Char
  open Homotopy Char
  open Homology Char

  opening : String → String → Maybe String
  opening d r with loop? _≟_ (toList d) (toList r)
  ... | yes (x , _) = just (fromList x)
  ... | no _ = nothing

  -- ab → a ā a b → ba. Insert one spur and erase a different one.
  detour : Free (walk (toList "ab")) (walk (toList "ba"))
  detour = bwd (erase a C.rot-refl C.rot-refl) ◅
    fwd (erase (back a) ([ a ] , (back a ∷ walk (toList "ab")) , refl , refl) C.rot-refl) ◅ ε
    where
    a = along 'a'
    module C = Period Edge

  in-hand : proj₁ (Equivalence.from (free-period (toList "ab") (toList "ba")) detour) ≡ [ 'a' ]
  in-hand = refl

  same-counts : Homologous (walk (toList "aabb")) (walk (toList "abab"))
  same-counts = Equivalence.from (quantities (toList "aabb") (toList "abab"))
    (Perm.prep 'a' (Perm.swap 'a' 'b' Perm.refl))

  different-circuits : ¬ Free (walk (toList "aabb")) (walk (toList "abab"))
  different-circuits h = toWitnessFalse {a? = loop? _≟_ (toList "aabb") (toList "abab")} tt
    (Equivalence.from (free-period _ _) h)
