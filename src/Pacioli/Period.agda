{-# OPTIONS --safe #-}

module Pacioli.Period where

open import Data.List.Base using (List; []; _∷_; [_]; _++_; initLast; _∷ʳ′_; length)
open import Data.List.Properties using (++-assoc; ++-cancelˡ; ++-identityʳ; ∷-injective;
  ∷ʳ-injective; ≡-dec)
open import Data.List.Relation.Binary.Permutation.Propositional as Perm using (_↭_)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (++-comm; ++⁺ʳ; ↭-length)
open import Data.Nat.Properties using (suc-injective)
open import Data.Product.Base using (∃; _×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔; Equivalence)
open import Relation.Binary.Definitions using (Decidable; DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; module ≡-Reasoning)
open import Relation.Binary.Structures using (IsEquivalence)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no; map′)
open import Pacioli.Adequacy using (module Continuations)
open import Pacioli.Custody

module Period (A : Set) where
  open Continuations A using (Stable)
  open Custody A

  private variable d r s : List A

  -- The two boundary words are specified, the opening stock is not.
  Loop : List A → List A → Set
  Loop d r = ∃ λ x → ∃ λ (f : Flow x x) → delivered f ≡ d × received f ≡ r

  Rotation : List A → List A → Set
  Rotation d r = ∃ λ u → ∃ λ v → d ≡ u ++ v × r ≡ v ++ u

  turn : ∀ u v → Flow u u
  turn u v = flow (v ++ u) (u ++ v) (sym (++-assoc u v u))

  private
    -- Move the last letter back to the front, adjusting the cut.
    rewind : ∀ a d → Rotation (d ++ [ a ]) r → Rotation (a ∷ d) r
    rewind a d (u , v , eq , refl) with initLast v
    ... | [] = [ a ] , d , refl , sym (trans eq (++-identityʳ u))
    ... | w ∷ʳ′ b with ∷ʳ-injective d (u ++ w) (trans eq (sym (++-assoc u w [ b ])))
    ...   | refl , refl = (a ∷ u) , w , refl , ++-assoc w [ a ] u

  -- Each letter in hand forces the next delivery and advances the cut
  -- by one. Stock can be longer than a whole trip round the circle.
  peel : ∀ x d r → x ++ r ≡ d ++ x → Rotation d r
  peel [] d r eq = [] , d , refl , eq
  peel x@(_ ∷ _) [] r eq = [] , [] , refl , ++-cancelˡ x r [] (trans eq (sym (++-identityʳ x)))
  peel (a ∷ x) (b ∷ d) r eq with ∷-injective eq
  ... | refl , rest = rewind a d (peel x (d ++ [ a ]) r (trans rest (sym (++-assoc d [ a ] x))))

  cyclic : ∀ d r → Loop d r ⇔ Rotation d r
  cyclic d r = mk⇔ (λ { (x , f , refl , refl) → peel x d r (fifo f) })
    (λ { (u , v , refl , refl) → u , turn u v , refl , refl })

  rot-refl : Rotation d d
  rot-refl {d} = [] , d , refl , sym (++-identityʳ d)

  rot-sym : Rotation d r → Rotation r d
  rot-sym (u , v , p , q) = v , u , q , p

  -- The common word is the handoff between two returning stages.
  rot-trans : Rotation d r → Rotation r s → Rotation d s
  rot-trans (u , v , refl , refl) (x , y , eq , refl) =
    peel (u ++ x) _ _ (fifo (pipeline (turn x y) (turn u v) (sym eq)))

  rot-perm : Rotation d r → d ↭ r
  rot-perm (u , v , refl , refl) = ++-comm u v

  private
    -- Try the cut at the front, then all cuts after the first letter.
    split? : ∀ xs (P : List A → List A → Set) → Decidable P →
      Dec (∃ λ u → ∃ λ v → xs ≡ u ++ v × P u v)
    split? xs P test with test [] xs
    ... | yes p = yes ([] , xs , refl , p)
    split? [] P test | no fail = no λ where
      ([] , _ , refl , p) → fail p
      (_ ∷ _ , _ , () , _)
    split? (a ∷ xs) P test | no fail with split? xs (λ u → P (a ∷ u)) (λ u → test (a ∷ u))
    ... | yes (u , v , refl , p) = yes ((a ∷ u) , v , refl , p)
    ... | no later = no λ where
      ([] , _ , refl , p) → fail p
      (_ ∷ u , v , refl , p) → later (u , v , refl , p)

  loop? : DecidableEquality A → Decidable Loop
  loop? eq d r = map′ from to (split? d (λ u v → r ≡ v ++ u) (λ u v → ≡-dec eq r (v ++ u)))
    where open Equivalence (cyclic d r)

  private
    open ≡-Reasoning

    -- Wherever we cut two laps of the same word, we get two equal laps.
    twice : ∀ u v d → u ++ v ≡ d ++ d → ∃ λ w → Rotation d w × v ++ u ≡ w ++ w
    twice [] v d eq = d , rot-refl , trans (++-identityʳ v) eq
    twice (a ∷ u) v (b ∷ d) eq with ∷-injective eq
    ... | refl , rest with twice u (v ++ [ a ]) (d ++ [ a ]) (begin
      u ++ (v ++ [ a ])         ≡⟨ sym (++-assoc u v [ a ]) ⟩
      (u ++ v) ++ [ a ]         ≡⟨ cong (_++ [ a ]) rest ⟩
      (d ++ (a ∷ d)) ++ [ a ]   ≡⟨ ++-assoc d (a ∷ d) [ a ] ⟩
      d ++ (a ∷ (d ++ [ a ]))   ≡⟨ sym (++-assoc d [ a ] (d ++ [ a ])) ⟩
      (d ++ [ a ]) ++ (d ++ [ a ]) ∎)
    ...   | w , c , p = w , rewind a d c , trans (sym (++-assoc v [ a ] u)) p

    same-cut : ∀ (x y : List A) {u v} → length x ≡ length y →
      x ++ u ≡ y ++ v → x ≡ y × u ≡ v
    same-cut [] [] _ eq = refl , eq
    same-cut (a ∷ x) (b ∷ y) len eq with ∷-injective eq
    ... | refl , rest with same-cut x y (suc-injective len) rest
    ...   | refl , refl = refl , refl

  -- To tell any two distinct words apart, append the first word to both.
  -- Even an observer who forgets the cut must now distinguish them.
  pin-cut : Rotation (d ++ d) (r ++ d) → d ≡ r
  pin-cut {d} {r} c with rot-trans c (r , d , refl , refl)
  ... | u , v , p , q with twice u v d (sym p)
  ...   | w , turn′ , eq with same-cut d w (↭-length (rot-perm turn′)) (trans q eq)
  ...     | first , second = trans first (sym second)

  -- Conversely, the finest stable equivalence that identifies all
  -- rotations is permutation. This works for any alphabet, even signed.
  perm-stable : Stable _↭_
  perm-stable π t = ++⁺ʳ t π

  module ForgetCut {R : List A → List A → Set} (eq : IsEquivalence R)
    (advance : Stable R) (forget : ∀ {u v} → Rotation u v → R u v) where
    private
      module E = IsEquivalence eq

      cut : ∀ u v → R (u ++ v) (v ++ u)
      cut u v = forget (u , v , refl , refl)

    -- Move a prefix to the end, where stability applies.
    prepend : ∀ w {u v} → R u v → R (w ++ u) (w ++ v)
    prepend w {u} {v} h = E.trans (cut w u) (E.trans (advance h w) (cut v w))

    perm : ∀ {u v} → u ↭ v → R u v
    perm Perm.refl = E.refl
    perm (Perm.prep e π) = prepend [ e ] (perm π)
    perm (Perm.swap e f π) = E.trans (advance (cut [ e ] [ f ]) _) (prepend (f ∷ e ∷ []) (perm π))
    perm (Perm.trans π ρ) = E.trans (perm π) (perm ρ)
