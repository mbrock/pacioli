{-# OPTIONS --safe #-}

module Pacioli.Incidence where

open import Algebra.Bundles using (AbelianGroup)
open import Data.Bool.Base using (true; false)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Vec.Functional using (Vector; tail)
open import Function.Base using (id; _∘_)
open import Relation.Binary.PropositionalEquality.Core as Eq using (_≡_; _≢_)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Nullary.Negation.Core using (¬_)

open import Pacioli.Accounting using (module Columns)
open import Pacioli.Forest using (module Forest)
open import Pacioli.Reporting using (module Reporting)

-- A row on edges induces a signed row on vertices. Everything below
-- works in the Pacioli group, including when the amounts are vectors.
module Incidence (m : ℕ) where
  open Columns m
  open Reporting m
  open Forest
  open AbelianGroup P.abelianGroup renaming (Carrier to T)
  open import Algebra.Consequences.Setoid setoid using (comm∧assoc⇒middleFour)
  open import Algebra.Properties.AbelianGroup P.abelianGroup
    using (⁻¹-anti-homo‿-; x≈y⇒x∙y⁻¹≈ε; x∙y⁻¹≈ε⇒x≈y)
    renaming (//-cong₂ to subtract; //-rightDividesˡ to restore)

  private variable n v : ℕ

  Row = Vector T

  blank : Row n
  blank _ = ε

  infixl 6 _⊕_ _⊖_
  _⊕_ _⊖_ : Row n → Row n → Row n
  (f ⊕ g) i = f i ∙ g i
  (f ⊖ g) i = f i - g i

  infix 4 _≃_
  _≃_ : Row n → Row n → Set
  f ≃ g = ∀ i → f i ≈ g i

  Agree : Mask n → Row n → Row n → Set
  Agree p f g = ∀ i → p i ≡ true → f i ≈ g i

  collect-⊖ : ∀ (q : Fin n → Fin v) f g → collect q (f ⊖ g) ≃ collect q f ⊖ collect q g
  collect-⊖ q f g j = trans (reflexive (collect-∙ q f (λ i → g i ⁻¹) j))
    (∙-congˡ (reflexive (collect-⁻¹ q g j)))

  collect-zero : ∀ (q : Fin n → Fin v) f → f ≃ blank → collect q f ≃ blank
  collect-zero q f eq j = trans (collect-net q f blank eq j) (reflexive (collect-ε q j))

  private
    exchange = comm∧assoc⇒middleFour ∙-cong comm assoc

    -- For collection, the destination of a zero balance is immaterial.
    ignore : ∀ (q r : Fin n → Fin v) f → (∀ i → q i ≢ r i → f i ≈ ε) → collect q f ≃ collect r f
    ignore {ℕ.zero} q r f off j = refl
    ignore {ℕ.suc n} q r f off j = ∙-cong head (ignore (tail q) (tail r) (tail f) (off ∘ suc) j)
      where
      zero-at : ∀ a → f zero ≈ ε → δ a (f zero) j ≈ ε
      zero-at a eq with a ≟ j
      ... | yes Eq.refl = trans (reflexive (δ-here a _)) eq
      ... | no ne = reflexive (δ-away a j _ ne)
      head : δ (q zero) (f zero) j ≈ δ (r zero) (f zero) j
      head with q zero ≟ r zero
      ... | yes eq = reflexive (Eq.cong (λ a → δ a (f zero) j) eq)
      ... | no ne = trans (zero-at (q zero) (off zero ne)) (sym (zero-at (r zero) (off zero ne)))

  module On {n v : ℕ} (s t : Fin n → Fin v) where
    open Survey s t

    ∂ : Row n → Row v
    ∂ f = collect s f ⊖ collect t f

    ∂-⊕ : ∀ f g → ∂ (f ⊕ g) ≃ ∂ f ⊕ ∂ g
    ∂-⊕ f g j = trans (subtract (reflexive (collect-∙ s f g j)) (reflexive (collect-∙ t f g j)))
      (exchange _ _ _ _)

    ∂-neg : ∀ f → ∂ (λ i → f i ⁻¹) ≃ (λ j → ∂ f j ⁻¹)
    ∂-neg f j = subtract (reflexive (collect-⁻¹ s f j)) (reflexive (collect-⁻¹ t f j))

    ∂-⊖ : ∀ f g → ∂ (f ⊖ g) ≃ ∂ f ⊖ ∂ g
    ∂-⊖ f g j = trans (∂-⊕ f (λ i → g i ⁻¹) j) (∙-congˡ (∂-neg g j))

    ∂-δ : ∀ i a → ∂ (δ i a) ≃ δ (s i) a ⊖ δ (t i) a
    ∂-δ i a j = subtract (reflexive (collect-δ s i a j)) (reflexive (collect-δ t i a j))

    -- Each component is a separate trial balance. A pinned edge cannot
    -- move any of the residual flow from one component to another.
    components-zero : ∀ p f → Agree p f blank → collect (With.label p) (∂ f) ≃ blank
    components-zero p f off j = trans (collect-⊖ L (collect s f) (collect t f) j)
      (x≈y⇒x∙y⁻¹≈ε (trans (reflexive (collect-∘ s L f j))
        (trans (ignore (L ∘ s) (L ∘ t) f step j) (sym (reflexive (collect-∘ t L f j))))))
      where
      L = With.label p
      step : ∀ i → L (s i) ≢ L (t i) → f i ≈ ε
      step i ne with p i in e
      ... | true = off i e
      ... | false = ⊥-elim (ne (With.same p i e))

    -- Orient a walk by its endpoints. Intermediate vertices cancel,
    -- including repeated visits and immediate reversals.
    send : ∀ {p x y} → Walk p x y → T → Row n
    send stay a = blank
    send (edge i _) a = δ i a
    send (back w) a i = send w a i ⁻¹
    send (u ⋯ w) a = send u a ⊕ send w a

    avoids : ∀ {p x y} (w : Walk p x y) a → Agree p (send w a) blank
    avoids stay a j h = refl
    avoids (edge i free) a j h = reflexive (δ-away i j a (λ { Eq.refl → absurd (Eq.trans (Eq.sym free) h) }))
      where absurd : false ≢ true; absurd ()
    avoids (back w) a j h = ⁻¹-cong (avoids w a j h)
    avoids (u ⋯ w) a j h = trans (∙-cong (avoids u a j h) (avoids w a j h)) (identityˡ _)

    endpoints : ∀ {p x y} (w : Walk p x y) a → ∂ (send w a) ≃ δ x a ⊖ δ y a
    endpoints {x = x} stay a j = trans (subtract (reflexive (collect-ε s j)) (reflexive (collect-ε t j)))
      (trans (inverseʳ ε) (sym (inverseʳ (δ x a j))))
    endpoints (edge i _) a = ∂-δ i a
    endpoints (back w) a j = trans (∂-neg (send w a) j)
      (trans (⁻¹-cong (endpoints w a j)) (⁻¹-anti-homo‿- _ _))
    endpoints (u ⋯ w) a j = trans (∂-⊕ (send u a) (send w a) j)
      (trans (∙-cong (endpoints u a j) (endpoints w a j))
        (trans (sym (assoc _ _ _)) (∙-congʳ (restore _ _))))

    -- A second route lets us prescribe any change on i without leaving
    -- a trace on the vertices or moving any previously pinned edge.
    module Circuit (p : Mask n) (i : Fin n) (free : p i ≡ false) (w : Detour p i) (a : T) where
      change : Row n
      change = δ i a ⊖ send w a

      invisible : ∂ change ≃ blank
      invisible j = trans (∂-⊖ (δ i a) (send w a) j)
        (x≈y⇒x∙y⁻¹≈ε (trans (∂-δ i a j) (sym (endpoints w a j))))

      amount : change i ≈ a
      amount = trans (subtract (reflexive (δ-here i a)) (avoids w a i (pinned p i))) (identityʳ _)

      untouched : Agree p change blank
      untouched j h with i ≟ j
      ... | yes Eq.refl = ⊥-elim (absurd (Eq.trans (Eq.sym free) h))
        where absurd : false ≢ true; absurd ()
      ... | no ne = x≈y⇒x∙y⁻¹≈ε (trans (reflexive (δ-away i j a ne))
        (sym (avoids w a j (Eq.trans (other p i j ne) h))))

    -- With no second route, sum the boundary on the source side of the
    -- cut. All internal contributions cancel; only edge i crosses it.
    cut : ∀ p i → ¬ Detour p i → ∀ f → Agree p f blank →
      let L = With.label (pin p i) in collect L (∂ f) (L (s i)) ≈ f i
    cut p i bridge f off = trans (x∙y⁻¹≈ε⇒x≈y _ _ difference)
      (trans (collect-⊖ L (collect s d) (collect t d) j)
        (trans (subtract (reflexive (source s)) (reflexive (source t)))
          (trans (subtract (reflexive (δ-here j (f i))) (reflexive (δ-away (L (t i)) j (f i) apart)))
            (identityʳ _))))
      where
      module C = With (pin p i)
      L = C.label
      j = L (s i)
      d = δ i (f i)
      source : ∀ a → collect L (collect a d) j ≡ δ (L (a i)) (f i) j
      source a = Eq.trans (collect-∘ a L d j) (collect-δ (L ∘ a) i (f i) j)
      apart : L (t i) ≢ j
      apart eq = bridge (C.connects _ _ (Eq.sym eq))
      removed : Agree (pin p i) (f ⊖ d) blank
      removed a h with i ≟ a
      ... | yes Eq.refl = x≈y⇒x∙y⁻¹≈ε (sym (reflexive (δ-here i (f i))))
      ... | no ne = x≈y⇒x∙y⁻¹≈ε (trans (off a (Eq.trans (Eq.sym (other p i a ne)) h))
        (sym (reflexive (δ-away i a (f i) ne))))
      difference : collect L (∂ f) j - collect L (∂ d) j ≈ ε
      difference = trans (sym (collect-⊖ L (∂ f) (∂ d) j))
        (trans (sym (collect-net L (∂ (f ⊖ d)) (∂ f ⊖ ∂ d) (∂-⊖ f d) j))
          (components-zero (pin p i) (f ⊖ d) removed j))

    fixed : ∀ p i → ¬ Detour p i → ∀ f g → Agree p f g → ∂ f ≃ ∂ g → f i ≈ g i
    fixed p i bridge f g agree eq = x∙y⁻¹≈ε⇒x≈y _ _
      (trans (sym (cut p i bridge (f ⊖ g) (λ a h → x≈y⇒x∙y⁻¹≈ε (agree a h))))
        (collect-zero (With.label (pin p i)) (∂ (f ⊖ g))
          (λ j → trans (∂-⊖ f g j) (x≈y⇒x∙y⁻¹≈ε (eq j))) _))

    unique : ∀ p → Acyclic p → ∀ f g → Agree p f g → ∂ f ≃ ∂ g → f ≃ g
    unique p tree f g agree eq i with p i in h
    ... | true = agree i h
    ... | false = fixed p i (tree i h) f g agree eq

    -- Route the demand at each vertex to the root of its component.
    -- What remains there is exactly that component's discrepancy.
    module Solve (p : Mask n) where
      open With p

      private
        root = base ∘ label

        gather : ∀ {k} → (Fin k → Fin v) → Row k → Row n
        gather {ℕ.zero} a f = blank
        gather {ℕ.suc k} a f = send (reach (a zero)) (f zero) ⊕ gather (tail a) (tail f)

        free : ∀ {k} (a : Fin k → Fin v) f → Agree pins (gather a f) blank
        free {ℕ.zero} a f i h = refl
        free {ℕ.suc k} a f i h = trans (∙-cong (avoids (reach (a zero)) (f zero) i h)
          (free (tail a) (tail f) i h)) (identityˡ _)

        effect : ∀ {k} (a : Fin k → Fin v) f → ∂ (gather a f) ≃ collect a f ⊖ collect (root ∘ a) f
        effect {ℕ.zero} a f j = subtract (reflexive (collect-ε s j)) (reflexive (collect-ε t j))
        effect {ℕ.suc k} a f j = trans (∂-⊕ (send (reach (a zero)) (f zero)) (gather (tail a) (tail f)) j)
          (trans (∙-cong (endpoints (reach (a zero)) (f zero) j) (effect (tail a) (tail f) j))
            (exchange _ _ _ _))

      -- Start from any proposed amounts on the pins; the entries on
      -- the other edges are just initial guesses, corrected by gather.
      solve : Row v → Row n → Row n
      solve w f = gather id (w ⊖ ∂ f) ⊕ f

      keeps : ∀ w f → Agree pins (solve w f) f
      keeps w f i h = trans (∙-congʳ (free id (w ⊖ ∂ f) i h)) (identityˡ _)

      Compatible : Row v → Row n → Set
      Compatible w f = collect label (w ⊖ ∂ f) ≃ blank

      necessary : ∀ w f g → ∂ g ≃ w → Agree p g f → Compatible w f
      necessary w f g eq agree j = trans (collect-net label (w ⊖ ∂ f) (∂ (g ⊖ f))
        (λ a → sym (trans (∂-⊖ g f a) (∙-congʳ (eq a)))) j)
        (components-zero p (g ⊖ f) (λ i h → x≈y⇒x∙y⁻¹≈ε (agree i h)) j)

      sufficient : ∀ w f → Compatible w f → ∂ (solve w f) ≃ w
      sufficient w f ok j = trans (∂-⊕ (gather id d) f j)
        (trans (∙-congʳ (trans (effect id d j)
          (trans (subtract (reflexive (collect-id d j)) residual) (identityʳ _)))) (restore _ _))
        where
        d = w ⊖ ∂ f
        residual = trans (sym (reflexive (collect-∘ label base d j))) (collect-zero base (collect label d) ok j)
