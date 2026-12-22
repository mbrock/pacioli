{-# OPTIONS --safe #-}

module Pacioli.History where

open import Data.Bool.Base using (true)
import Data.Bool.Properties as B
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Properties using (++-assoc; ++-monoid)
open import Data.List.Relation.Binary.Permutation.Propositional using (↭-refl)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (¬x∷xs↭[])
open import Data.Nat.Base using (ℕ; _⊔_; _≤′_; ≤′-refl; ≤′-step)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (∃; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (_⇔_; mk⇔; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans)
open import Relation.Nullary.Negation.Core using (¬_)
open import Pacioli.Custody
open import Pacioli.Homotopy
open import Pacioli.Homology
open import Pacioli.Settlement
open import Pacioli.Signal

module History (A : Set) where
  open Custody A
  open Settlement A
  open import Data.Bool.Base public using () renaming
    (Bool to Side; false to customer; true to supplier; _≤_ to _⟶_; b≤b to rail; f≤t to across)
  open import Algebra.Properties.Monoid.Divisibility (++-monoid A)
    using (∣ˡ-trans; ∣ˡ-refl) renaming (x∣ˡy⇒zx∣ˡzy to prepend)

  private
    variable
      i j k : ℕ
      s t u : Side

    clock-thin : (p q : i ≤′ j) → p ≡ q
    clock-thin ≤′-refl ≤′-refl = refl
    clock-thin ≤′-refl (≤′-step q) = ⊥-elim (ℕ.1+n≰n (ℕ.≤′⇒≤ q))
    clock-thin (≤′-step p) ≤′-refl = ⊥-elim (ℕ.1+n≰n (ℕ.≤′⇒≤ p))
    clock-thin (≤′-step p) (≤′-step q) = cong ≤′-step (clock-thin p q)

  -- A functor from clock × [1] to the one-object category of words.
  -- No inventory or FIFO law is specified separately.
  record Strip : Set where
    field
      label : i ≤′ j → s ⟶ t → List A
      unit : ∀ i s → label {i} ≤′-refl (rail {s}) ≡ []
      paste : (p : i ≤′ j) (q : j ≤′ k) (a : s ⟶ t) (b : t ⟶ u) →
        label (ℕ.≤′-trans p q) (B.≤-trans a b) ≡ label p a ++ label q b

    stock : ℕ → List A
    stock i = label {i} ≤′-refl across

    -- Read the diagonal by crossing at the beginning or at the end.
    square : i ≤′ j → Flow (stock i) (stock j)
    square p = flow (label p (rail {supplier})) (label p (rail {customer}))
      (trans (sym (paste ≤′-refl p across rail))
        (trans (cong (λ q → label q across) (clock-thin _ p)) (paste p ≤′-refl rail across)))

    read : Run
    read = run stock (λ i → square (≤′-step ≤′-refl))

    read-window : (p : i ≤′ j) → window read p ≡ square p
    read-window {i} ≤′-refl = same-flow (sym (unit i supplier)) (sym (unit i customer))
    read-window (≤′-step {j} p) = trans (cong (_then tick read j) (read-window p))
      (same-flow (sym (paste p (≤′-step ≤′-refl) rail rail))
                 (sym (paste p (≤′-step ≤′-refl) rail rail)))

    -- Lift from the customer at time zero to the tree of finite prefixes.
    position : Side → ℕ → List A
    position s i = label {j = i} ℕ.z≤′n (B.≤-minimum s)

    lift : (p : i ≤′ j) (a : s ⟶ t) → position t j ≡ position s i ++ label p a
    lift {s = s} p a = trans (cong₂ label (clock-thin _ _) (B.≤-irrelevant _ _))
      (paste ℕ.z≤′n p (B.≤-minimum s) a)

    unique-lift : (x : Side → ℕ → List A) → x customer 0 ≡ [] →
      (∀ {i j s t} (p : i ≤′ j) (a : s ⟶ t) → x t j ≡ x s i ++ label p a) →
      ∀ s i → x s i ≡ position s i
    unique-lift x origin step s i = trans (step ℕ.z≤′n (B.≤-minimum s)) (cong (_++ position s i) origin)

    output supply : ℕ → List A
    output = position customer
    supply = position supplier

    supplied : ∀ i → supply i ≡ stock 0 ++ label (ℕ.z≤′n {i}) (rail {supplier})
    supplied i = lift ℕ.z≤′n (rail {supplier})

    gap : ∀ i → supply i ≡ output i ++ stock i
    gap i = lift ≤′-refl across

    advance : i ≤′ j → s ⟶ t → position s i ⊑ position t j
    advance p a = suffix (label p a) (sym (lift p a))

    -- A finite or infinite word specified by all its finite prefixes.
    limit : Side → List A → Set
    limit s w = ∃ λ i → w ⊑ position s i

    directed : ∀ {s x y} → limit s x → limit s y →
      ∃ λ i → x ⊑ position s i × y ⊑ position s i
    directed {s} (i , x) (j , y) = i ⊔ j ,
      ∣ˡ-trans x (advance (ℕ.≤⇒≤′ (ℕ.m≤m⊔n i j)) (rail {s})) ,
      ∣ˡ-trans y (advance (ℕ.≤⇒≤′ (ℕ.m≤n⊔m i j)) (rail {s}))

    SameLimit : Set
    SameLimit = ∀ w → limit supplier w ⇔ limit customer w

    -- Conservation already gives one inclusion at the very same cut.
    included : ∀ w → limit customer w → limit supplier w
    included w (i , seen) = i , ∣ˡ-trans seen (advance ≤′-refl across)

    -- Pay today's inventory precisely by reaching today's supply vertex.
    caught : (p : i ≤′ j) → (stock i ⊑ label p (rail {customer})) ⇔ (supply i ⊑ output j)
    caught {i} p rewrite gap i | lift p (rail {customer}) =
      mk⇔ (prepend (output i)) (cancel-prefix (output i))

  open Strip public

  -- Draw the whole strip from the individual custody squares of a run.
  draw : Run → Strip
  label (draw r) p (rail {customer}) = delivered (window r p)
  label (draw r) p (rail {supplier}) = received (window r p)
  label (draw r) {j = j} p across = delivered (window r p) ++ held r j
  unit (draw r) i customer = refl
  unit (draw r) i supplier = refl
  paste (draw r) p q (rail {customer}) rail = cong delivered (cut r p q)
  paste (draw r) p q (rail {supplier}) rail = cong received (cut r p q)
  paste (draw r) {k = k} p q rail across rewrite cut r p q =
    ++-assoc (delivered (window r p)) (delivered (window r q)) (held r k)
  paste (draw r) {j = j} {k = k} p q across rail rewrite cut r p q
    | ++-assoc (delivered (window r p)) (delivered (window r q)) (held r k)
    | sym (fifo (window r q)) = sym (++-assoc (delivered (window r p)) (held r j) (received (window r q)))

  -- Inverse on every window and every arrow, without function extensionality.
  read-draw : ∀ r (p : i ≤′ j) → window (read (draw r)) p ≡ window r p
  read-draw r p = trans (read-window (draw r) p) (same-flow refl refl)

  draw-read : ∀ h (p : i ≤′ j) (a : s ⟶ t) → label (draw (read h)) p a ≡ label h p a
  draw-read h p (rail {customer}) = cong delivered (read-window h p)
  draw-read h p (rail {supplier}) = cong received (read-window h p)
  draw-read {j = j} h p across = trans (cong (_++ stock h j) (cong delivered (read-window h p)))
    (sym (paste h p ≤′-refl rail across))

  settlement-at-infinity : ∀ r → Settles r ⇔ SameLimit (draw r)
  settlement-at-infinity r = mk⇔ (λ paid w → mk⇔ (cover paid w) (D.included w)) pay
    where
    module D = Strip (draw r)

    cover : Settles r → ∀ w → D.limit supplier w → D.limit customer w
    cover paid w (i , seen) with paid i
    ... | j , p , done = j , ∣ˡ-trans seen (Equivalence.to (D.caught p) done)

    -- The prefix witness may predate i. Carry it to the later cut.
    pay : D.SameLimit → Settles r
    pay same i with Equivalence.to (same (D.supply i)) (i , ∣ˡ-refl)
    ... | j , seen = i ⊔ j , p , Equivalence.from (D.caught p)
      (∣ˡ-trans seen (D.advance q (rail {customer})))
      where
      p = ℕ.≤⇒≤′ (ℕ.m≤m⊔n i j)
      q = ℕ.≤⇒≤′ (ℕ.m≤n⊔m i j)

  open Homotopy A using (walk)
  open Homology A using (Homologous; quantities)
  open Signal A using (repeat; cycle; light)

  -- On the forward boundary a nonempty word cannot wind back to zero.
  light-winding : ∀ {x y} (f : Flow x y) →
    (light f ≡ true) ⇔ ((x ≡ []) ⊎ ¬ Homologous (walk (delivered f)) [])
  light-winding {[]} f = mk⇔ (λ _ → inj₁ refl) (λ _ → refl)
  light-winding {_ ∷ _} (flow _ [] _) = mk⇔ (λ ())
    (λ { (inj₁ ()) ; (inj₂ nonzero) → ⊥-elim (nonzero ↭-refl) })
  light-winding {_ ∷ _} (flow _ (a ∷ d) _) = mk⇔
    (λ _ → inj₂ λ h → ¬x∷xs↭[] (Equivalence.to (quantities (a ∷ d) []) h)) (λ _ → refl)

  -- The net change of a returning shift is always zero. The winding of
  -- either boundary on its own tells us whether work went round.
  circulation : ∀ {x} (f : Flow x x) →
    SameLimit (draw (repeat f)) ⇔ ((x ≡ []) ⊎ ¬ Homologous (walk (delivered f)) [])
  circulation f = mk⇔ (λ same → W.to (C.to (S.from same))) (λ ok → S.to (C.from (W.from ok)))
    where
    module S = Equivalence (settlement-at-infinity (repeat f))
    module C = Equivalence (cycle f)
    module W = Equivalence (light-winding f)

module Handover where
  open import Data.Char.Base using (Char)
  open import Data.List.Properties using (++-identityʳ-unique)
  open import Data.Nat.Base using (suc; _+_)
  open import Data.String.Base using (String; fromList; toList)
  open import Pacioli.BufferTime using (module Shifts)
  open History Char

  cursors : Settlement.Run Char → ℕ → String × String
  cursors r i = fromList (output (draw r) i) , fromList (supply (draw r) i)

  module Moving = Strip (draw Shifts.Moving.history)
  module Stalled = Strip (draw Shifts.Stalled.history)

  moving : Moving.SameLimit
  moving = Equivalence.to (settlement-at-infinity _) Shifts.always-paid

  stalled : ¬ Stalled.SameLimit
  stalled same = Shifts.never-paid (Equivalence.from (settlement-at-infinity _) same)

  apart : ∀ i → ¬ (Moving.output i ≡ Moving.supply i)
  apart i eq with ++-identityʳ-unique (Moving.output i) (trans eq (Moving.gap i))
  ... | ()

  private
    four : ∀ i → i ≤′ 4 + i
    four i = ≤′-step (≤′-step (≤′-step (≤′-step ≤′-refl)))

    two-sends : ∀ i → Moving.label (four i) (rail {customer}) ≡ toList "abab"
    two-sends 0 = refl
    two-sends 1 = refl
    two-sends (suc (suc i)) = two-sends i

  -- Four shifts later the customer is exactly where the supplier was.
  lag : ∀ i → Moving.output (4 + i) ≡ Moving.supply i
  lag i = trans (Moving.lift (four i) (rail {customer}))
    (trans (cong (Moving.output i ++_) (two-sends i)) (sym (Moving.gap i)))
