{-# OPTIONS --safe #-}

module Pacioli.Forest where

open import Data.Bool.Base using (Bool; true; false)
import Data.Bool.Properties as Bool
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc; punchIn; punchOut)
open import Data.Fin.Properties using (_≟_; punchInᵢ≢i; punchIn-injective; punchIn-punchOut; injective⇒≤; all?)
open import Data.Nat.Base as ℕ using (ℕ; _+_; _≤_; s≤s)
import Data.Nat.Properties as ℕ
open import Data.Vec.Functional using (Vector; _∷_; tail)
open import Function.Base using (id; _∘_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; _≗_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable as Dec using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_)

-- A pinned edge has a separately recorded balance. Only unpinned edges
-- can carry an undetected change. Parallel edges have distinct names.
module Forest where
  private variable n v : ℕ

  Mask = Vector Bool

  none : Mask n
  none _ = false

  pin : Mask n → Fin n → Mask n
  pin m zero = true ∷ tail m
  pin m (suc i) = m zero ∷ pin (tail m) i

  pinned : ∀ (m : Mask n) i → pin m i i ≡ true
  pinned m zero = refl
  pinned m (suc i) = pinned (tail m) i

  other : ∀ (m : Mask n) i j → i ≢ j → pin m i j ≡ m j
  other m zero zero ne = ⊥-elim (ne refl)
  other m zero (suc j) ne = refl
  other m (suc i) zero ne = refl
  other m (suc i) (suc j) ne = other (tail m) i j (ne ∘ cong suc)

  private
    tick : Bool → ℕ → ℕ
    tick true = ℕ.suc
    tick false = id

  count : Mask n → ℕ
  count {ℕ.zero} m = 0
  count {ℕ.suc n} m = tick (m zero) (count (tail m))

  private
    monotone : ∀ {m p : Mask n} → (∀ i → m i ≡ true → p i ≡ true) → count m ≤ count p
    monotone {ℕ.zero} sub = ℕ.≤-refl
    monotone {ℕ.suc n} {m} {p} sub with m zero | p zero | sub zero
    ... | false | false | _ = monotone (sub ∘ suc)
    ... | false | true  | _ = ℕ.m≤n⇒m≤1+n (monotone (sub ∘ suc))
    ... | true  | true  | _ = s≤s (monotone (sub ∘ suc))
    ... | true  | false | f = ⊥-elim (absurd (f refl))
      where absurd : false ≢ true; absurd ()

    extra : ∀ (m : Mask n) i → m i ≡ false → ℕ.suc (count m) ≤ count (pin m i)
    extra m zero e rewrite e = ℕ.≤-refl
    extra m (suc i) e with m zero
    ... | true  = s≤s (extra (tail m) i e)
    ... | false = extra (tail m) i e

  -- Delete component a, sending its members to b. The surviving names
  -- still have representatives, so counting names counts components.
  private module Merge {c : ℕ} (a b : Fin (ℕ.suc c)) (ne : a ≢ b) where
    rename : Fin (ℕ.suc c) → Fin c
    rename x with a ≟ x
    ... | yes _ = punchOut ne
    ... | no ax = punchOut ax

    kept : ∀ x → a ≢ x → punchIn a (rename x) ≡ x
    kept x ax with a ≟ x
    ... | yes eq = ⊥-elim (ax eq)
    ... | no diff = punchIn-punchOut diff

    moved : punchIn a (rename a) ≡ b
    moved with a ≟ a
    ... | yes _ = punchIn-punchOut ne
    ... | no diff = ⊥-elim (diff refl)

    joined : rename a ≡ rename b
    joined = punchIn-injective a _ _ (trans moved (sym (kept b ne)))

    section : rename ∘ punchIn a ≗ id
    section j = punchIn-injective a _ _ (kept _ (punchInᵢ≢i a j ∘ sym))

  module Graph (s t : Fin n → Fin v) where
    data Walk (m : Mask n) : Fin v → Fin v → Set where
      stay : ∀ {x} → Walk m x x
      edge : ∀ i → m i ≡ false → Walk m (s i) (t i)
      back : ∀ {x y} → Walk m x y → Walk m y x
      _⋯_ : ∀ {x y z} → Walk m x y → Walk m y z → Walk m x z
    infixr 5 _⋯_

    map-walk : ∀ {m p x y} → (∀ i → p i ≡ true → m i ≡ true) → Walk m x y → Walk p x y
    map-walk sub stay = stay
    map-walk {m} {p} sub (edge i free) = edge i (ok (p i) (sub i))
      where
      ok : ∀ b → (b ≡ true → m i ≡ true) → b ≡ false
      ok false _ = refl
      ok true f with trans (sym free) (f refl)
      ... | ()
    map-walk sub (back w) = back (map-walk sub w)
    map-walk sub (p ⋯ q) = map-walk sub p ⋯ map-walk sub q

    preserves : ∀ {m c} (f : Fin v → Fin c) → (∀ i → m i ≡ false → f (s i) ≡ f (t i)) →
      ∀ {x y} → Walk m x y → f x ≡ f y
    preserves f same stay = refl
    preserves f same (edge i free) = same i free
    preserves f same (back w) = sym (preserves f same w)
    preserves f same (p ⋯ q) = trans (preserves f same p) (preserves f same q)

    -- The extra pins do not break any component. Each vertex can still
    -- reach the representative of its original component without them.
    record Plan (m : Mask n) : Set where
      constructor plan
      field
        components : ℕ
        label : Fin v → Fin components
        base : Fin components → Fin v
        section : label ∘ base ≗ id
        same : ∀ i → m i ≡ false → label (s i) ≡ label (t i)
        pins : Mask n
        extends : ∀ i → m i ≡ true → pins i ≡ true
        reach : ∀ x → Walk pins x (base (label x))
        size : count pins + v ≡ n + components

      route : ∀ x y → label x ≡ label y → Walk pins x y
      route x y eq = subst (Walk pins x) (cong base eq) (reach x) ⋯ back (reach y)

      connects : ∀ x y → label x ≡ label y → Walk m x y
      connects x y eq = map-walk extends (route x y eq)

  private module Step (s t : Fin (ℕ.suc n) → Fin v) (m : Mask (ℕ.suc n)) where
    module Old = Graph (tail s) (tail t)
    open Graph s t

    lift : ∀ {p b x y} → Old.Walk p x y → Walk (b ∷ p) x y
    lift Old.stay = stay
    lift (Old.edge i free) = edge (suc i) free
    lift (Old.back w) = back (lift w)
    lift (p Old.⋯ q) = lift p ⋯ lift q

    link : (o : Old.Plan (tail m)) → m zero ≡ false →
      Old.Plan.label o (s zero) ≢ Old.Plan.label o (t zero) → Plan m
    link (Old.plan ℕ.zero f _ _ _ _ _ _ _) _ _ = empty (f (s zero))
      where empty : Fin 0 → Plan m; empty ()
    link (Old.plan (ℕ.suc c) f g fg same p sub reach size) free ne = plan c (J.rename ∘ f) (g ∘ punchIn a)
      (λ j → trans (cong J.rename (fg _)) (J.section j))
      (λ { zero _ → J.joined ; (suc i) h → cong J.rename (same i h) })
      (false ∷ p) (λ { zero h → ⊥-elim (absurd (trans (sym free) h)) ; (suc i) → sub i })
      (λ x → lift (reach x) ⋯ reroute (f x)) (trans size (ℕ.+-suc n c))
      where
      a = f (s zero); b = f (t zero)
      module J = Merge a b ne
      absurd : false ≢ true; absurd ()
      reroute : ∀ j → Walk (false ∷ p) (g j) (g (punchIn a (J.rename j)))
      reroute j with a ≟ j
      ... | no diff = subst (Walk _ (g j)) (cong g (sym (punchIn-punchOut diff))) stay
      ... | yes refl = subst (Walk _ (g a)) (cong g (sym (punchIn-punchOut ne)))
        (back (lift (reach (s zero))) ⋯ edge zero refl ⋯ lift (reach (t zero)))

    add : Old.Plan (tail m) → Plan m
    add old@(Old.plan c f g fg same p sub reach size) = choose (m zero) refl
      where
      skip : (m zero ≡ false → f (s zero) ≡ f (t zero)) → Plan m
      skip eq = plan c f g fg (λ { zero → eq ; (suc i) → same i })
        (true ∷ p) (λ { zero _ → refl ; (suc i) → sub i }) (λ x → lift (reach x)) (cong ℕ.suc size)
      choose : ∀ b → m zero ≡ b → Plan m
      choose true e = skip (λ h → ⊥-elim (absurd (trans (sym e) h)))
        where absurd : true ≢ false; absurd ()
      choose false e with f (s zero) ≟ f (t zero)
      ... | yes eq = skip (λ _ → eq)
      ... | no ne = link old e ne

  scan : (s t : Fin n → Fin v) (m : Mask n) → Graph.Plan s t m
  scan {ℕ.zero} {v} s t m = Graph.plan v id id (λ _ → refl) (λ ()) none (λ ()) (λ _ → Graph.stay) refl
  scan {ℕ.suc n} s t m = Step.add s t m (scan (tail s) (tail t) (tail m))

  module Survey (s t : Fin n → Fin v) where
    open Graph s t public

    module With (m : Mask n) where
      open Plan (scan s t m) public

      path? : ∀ x y → Dec (Walk m x y)
      path? x y = Dec.map′ (connects x y) (preserves label same) (label x ≟ label y)

      -- If another labelling respects all the remaining edges, its
      -- labels factor through ours. Count its distinct representatives.
      bound : ∀ {c} (f : Fin v → Fin c) (g : Fin c → Fin v) → f ∘ g ≗ id →
        (∀ i → m i ≡ false → f (s i) ≡ f (t i)) → c ≤ components
      bound f g fg flat = injective⇒≤ {f = label ∘ g} λ {i j} eq → trans (sym (fg i))
        (trans (preserves f flat (connects (g i) (g j) eq)) (fg j))

    Detour : Mask n → Fin n → Set
    Detour m i = Walk (pin m i) (s i) (t i)

    Acyclic : Mask n → Set
    Acyclic m = ∀ i → m i ≡ false → ¬ Detour m i

    detour? : ∀ m i → Dec (Detour m i)
    detour? m i = With.path? (pin m i) (s i) (t i)

    acyclic? : ∀ m → Dec (Acyclic m)
    acyclic? m = all? λ i → (m i Bool.≟ false) Dec.→? Dec.¬? (detour? m i)

    -- One more pin on a circuit would preserve the component count.
    -- But we have already used up the entire allowance n + c − v.
    forest : ∀ m → Acyclic (With.pins m)
    forest m i free detour = ℕ.1+n≰n (ℕ.≤-trans (extra A.pins i free)
      (ℕ.≤-trans (monotone B.extends) (ℕ.+-cancelʳ-≤ v _ _ below)))
      where
      module A = With m
      module B = With (pin A.pins i)
      flat : ∀ j → A.pins j ≡ false → B.label (s j) ≡ B.label (t j)
      flat j h with i ≟ j
      ... | yes refl = preserves B.label B.same detour
      ... | no ne = B.same j (trans (other A.pins i j ne) h)
      limit = injective⇒≤ {f = A.label ∘ B.base} λ {a b} eq → trans (sym (B.section a))
        (trans (preserves B.label flat (A.route (B.base a) (B.base b) eq)) (B.section b))
      below : count B.pins + v ≤ count A.pins + v
      below = ℕ.≤-trans (ℕ.≤-reflexive B.size)
        (ℕ.≤-trans (ℕ.+-mono-≤ ℕ.≤-refl limit) (ℕ.≤-reflexive (sym A.size)))

    -- Scanning a forest can add no new pins: the stored walk would be
    -- a detour around the very edge the scan had skipped.
    minimal : ∀ m → Acyclic m → count (With.pins none) ≤ count m
    minimal m tree = ℕ.≤-trans (ℕ.+-cancelʳ-≤ v _ _ le) (monotone sub)
      where
      module A = With none
      module B = With m
      le : count A.pins + v ≤ count B.pins + v
      le = ℕ.≤-trans (ℕ.≤-reflexive A.size)
        (ℕ.≤-trans (ℕ.+-mono-≤ ℕ.≤-refl (B.bound A.label A.base A.section (λ i _ → A.same i refl)))
          (ℕ.≤-reflexive (sym B.size)))
      sub : ∀ i → B.pins i ≡ true → m i ≡ true
      sub i h with m i in free
      ... | true = refl
      ... | false = ⊥-elim (tree i free (map-walk includes (B.route _ _ (B.same i free))))
        where
        includes : ∀ j → pin m i j ≡ true → B.pins j ≡ true
        includes j e with i ≟ j
        ... | yes refl = h
        ... | no ne = B.extends j (trans (sym (other m i j ne)) e)
