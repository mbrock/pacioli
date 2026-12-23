{-# OPTIONS --safe #-}

module Pacioli.Redundancy where

open import Algebra.Bundles using (AbelianGroup)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Fin.Properties using (_≟_; all?; any?)
open import Data.Nat.Base using (ℕ; _+_; zero; suc)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (∃; ∃₂; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Vec.Base using (replicate)
import Data.Vec.Properties as Vec
open import Function.Bundles using (_⇔_; mk⇔; Equivalence)
open import Relation.Binary.PropositionalEquality.Core as Eq using (_≡_; _≢_; refl)
open import Relation.Nullary.Decidable as Dec using (Dec; yes; no; toWitness; ¬?; _×?_; _⊎?_; _→?_)
open import Relation.Nullary.Negation.Core using (¬_)

open import Pacioli.Accounting using (module Columns)
open import Pacioli.Forest using (module Forest)
open import Pacioli.Geometry using (module Geometry)
open import Pacioli.Incidence using (module Incidence)
open import Pacioli.Ledger using (module Bookkeeping)
open import Pacioli.Reporting using (module Reporting)

-- One symbol is a whole balanced report. Different sheets can have
-- different numbers of lines. The decoder sees no detailed journal.
module Redundancy {n d : ℕ} (width : Fin d → ℕ)
  (q : ∀ i → Fin n → Fin (width i)) (m : ℕ) where
  open Bookkeeping m n using (Ledger; entries)
  open Incidence m using (_≃_)
  open Reporting m
  private
    module G = AbelianGroup (Columns.P.abelianGroup m)

  Packet : Set
  Packet = ∀ i → Bookkeeping.Ledger m (width i)

  send : Ledger → Packet
  send b i = Along.ledger (q i) b

  Matches : Ledger → Packet → Fin d → Set
  Matches b x i = collect (q i) (entries b) ≃ Bookkeeping.entries (x i)

  matches? : ∀ b x i → Dec (Matches b x i)
  matches? b x i = all? λ j → Vec.≡-dec ℕ._≟_ _ _

  Faithful : Set
  Faithful = ∀ b c → (∀ i → Matches b (send c) i) → entries b ≃ entries c

  module Pair (i j : Fin d) where
    module Shape = Geometry (q i) (q j)
    module B = Shape.Balances m

    Clear = Shape.Graph.Acyclic Forest.none
    clear? = Shape.Graph.acyclic? Forest.none

    Reads : Set
    Reads = ∀ b c → Matches b (send c) i → Matches b (send c) j → entries b ≃ entries c

    either : ∀ b x → Matches b x i → Matches b x j →
      ∀ k → k ≡ i ⊎ k ≡ j → Matches b x k
    either b x l r _ (inj₁ refl) = l
    either b x l r _ (inj₂ refl) = r

    reads : Clear → Reads
    reads tree b c a z h = B.sufficient Forest.none tree h b c a z (λ _ ())

    exact : ∀ a → a ≢ replicate m 0 → Reads ⇔ Clear
    exact a nz = mk⇔ (λ read → Equivalence.to (Probe.recovery Forest.none)
      (λ h b c p r _ → read b c p r h)) reads
      where module Probe = B.Probe a nz

    -- If two reports use exactly the available coordinates, a forest
    -- has just one component. Any two balanced sheets then fit.
    tight : width i + width j ≡ n + 1 → Clear → B.Independent
    tight size tree = B.independent λ a b → unique one (Shape.Plan.label a) (Shape.Plan.label b)
      where
      none-zero : ∀ k → Forest.count {k} Forest.none ≡ 0
      none-zero zero = refl
      none-zero (suc k) = none-zero k
      zero-pins = ℕ.n≤0⇒n≡0 (ℕ.≤-trans (Shape.Graph.minimal Forest.none tree)
        (ℕ.≤-reflexive (none-zero n)))
      one : Shape.components ≡ 1
      one = ℕ.+-cancelˡ-≡ n _ _ (Eq.trans (Eq.sym Shape.size)
        (Eq.trans (Eq.cong (_+ (width i + width j)) zero-pins) size))
      unique : ∀ {k} → k ≡ 1 → ∀ (a b : Fin k) → a ≡ b
      unique refl 0F 0F = refl

  -- Each fault hypothesis specifies the sheets still trustworthy.
  -- This permits correlated faults, e.g. all reports from one custodian.
  module Faults {h : ℕ} (keep : Fin h → Fin d → Set)
    (keep? : ∀ s i → Dec (keep s i)) where

    Fits : Fin h → Ledger → Packet → Set
    Fits s b x = ∀ i → keep s i → Matches b x i

    fits? : ∀ s b x → Dec (Fits s b x)
    fits? s b x = all? λ i → keep? s i →? matches? b x i

    -- Detection asks whether a change could pass as an intact packet.
    -- Correction asks whether two possible originals can disagree.
    Detects Corrects : Set
    Detects = ∀ s b c → Fits s b (send c) → ∀ i → Matches b (send c) i
    Corrects = ∀ s t b c x → Fits s b x → Fits t c x → entries b ≃ entries c

    Survivors : Fin h → Fin h → Set
    Survivors s t = ∀ b c → (∀ i → keep s i → keep t i → Matches b (send c) i) →
      entries b ≃ entries c

    detection : Faithful → Detects ⇔ (∀ s → Survivors s s)
    detection faithful = mk⇔
      (λ detect s b c eq → faithful b c (detect s b c (λ i r → eq i r r)))
      (λ enough s b c eq i → collect-net (q i) (entries b) (entries c)
        (enough s b c (λ i r _ → eq i r)))

    -- Discard the union of two possible faults. Conversely, splice two
    -- honest packets wherever the hypotheses permit different answers.
    correction : Corrects ⇔ (∀ s t → Survivors s t)
    correction = mk⇔ necessity suffices
      where
      necessity : Corrects → ∀ s t → Survivors s t
      necessity correct s t b c same = correct s t b c splice left right
        where
        splice : Packet
        splice i with keep? s i
        ... | yes _ = send b i
        ... | no _ = send c i
        left : Fits s b splice
        left i r with keep? s i
        ... | yes _ = λ _ → G.refl
        ... | no bad with bad r
        ... | ()
        right : Fits t c splice
        right i r with keep? s i
        ... | yes l = λ j → G.sym (same i l r j)
        ... | no _ = λ _ → G.refl

      suffices : (∀ s t → Survivors s t) → Corrects
      suffices enough s t b c x u v = enough s t b c λ i l r j →
        G.trans (u i l j) (G.sym (v i r j))

    -- A surviving forest pair determines the book under this hypothesis.
    Basis : Fin h → Set
    Basis s = ∃₂ λ i j → keep s i × keep s j × Pair.Clear i j

    detects : (∀ s → Basis s) → Detects
    detects basis s b c fits k = let i , j , l , r , tree = basis s in
      collect-net (q k) (entries b) (entries c) (Pair.reads i j tree b c (fits i l) (fits j r))

    -- Check every other trusted sheet against the candidate. Failure
    -- rules out all possible books, not just the one we constructed.
    explain? : ∀ s → Basis s → ∀ x → Dec (∃ λ b → Fits s b x)
    explain? s (i , j , l , r , tree) x = check (Pair.B.join? i j (x i) (x j))
      where
      check : Dec (∃ λ b → Matches b x i × Matches b x j) → Dec (∃ λ b → Fits s b x)
      check (no impossible) = no λ { (b , fits) → impossible (b , fits i l , fits j r) }
      check (yes (b , u , v)) = Dec.map′ (λ ok → b , ok) only (all? another?)
        where
        another? : ∀ k → Dec (keep s k → Matches b x k)
        another? k with k ≟ i | k ≟ j
        ... | yes refl | _ = yes λ _ → u
        ... | _ | yes refl = yes λ _ → v
        ... | no _ | no _ = keep? s k →? matches? b x k

        only : (∃ λ c → Fits s c x) → Fits s b x
        only (c , fits) k good a = G.trans (collect-net (q k) (entries b) (entries c) same a) (fits k good a)
          where
          same : entries b ≃ entries c
          same = Pair.reads i j tree b c (λ z → G.trans (u z) (G.sym (fits i l z)))
            (λ z → G.trans (v z) (G.sym (fits j r z)))

    decode? : (∀ s → Basis s) → ∀ x → Dec (∃₂ λ s b → Fits s b x)
    decode? basis x = any? λ s → explain? s (basis s) x

  module One = Faults {d} (λ s i → i ≢ s) (λ s i → ¬? (i ≟ s))

  Consistent : Packet → Set
  Consistent x = ∃ λ b → ∀ i → Matches b x i

  consistent? : ∀ i j → Pair.Clear i j → ∀ x → Dec (Consistent x)
  consistent? i j tree x = Dec.map′ (λ { (b , ok) → b , λ k → ok k tt })
    (λ { (b , ok) → b , λ k _ → ok k }) (All.explain? 0F (i , j , tt , tt , tree) x)
    where module All = Faults {1} (λ _ _ → ⊤) (λ _ _ → yes tt)

  -- Once the alarm sounds, explaining away different sheets must
  -- change the reconstructed book. Otherwise it fits every sheet.
  different : ∀ x → ¬ Consistent x → ∀ s t → s ≢ t → ∀ b c →
    One.Fits s b x → One.Fits t c x → ¬ (entries b ≃ entries c)
  different x alarm s t ne b c l r eq = alarm (b , all)
    where
    all : ∀ i → Matches b x i
    all i with i ≟ s
    ... | no away = l i away
    ... | yes refl = λ a → G.trans (collect-net (q i) (entries b) (entries c) eq a) (r i ne a)

  AnyTwo : Set
  AnyTwo = ∀ i j → i ≢ j → Pair.Clear i j

  anyTwo? : Dec AnyTwo
  anyTwo? = all? λ i → all? λ j → ¬? (i ≟ j) →? Pair.clear? i j

-- With three sheets, any two suffice for detection. With four this
-- very same test is necessary and sufficient for correction.
private
  -- These two indices become the arguments to every report lookup
  -- during reconstruction. Select them without searching the chart.
  other : ∀ {d} s → ∃₂ λ (i j : Fin (3 + d)) → i ≢ j × i ≢ s × j ≢ s
  other 0F = 1F , 2F , (λ ()) , (λ ()) , (λ ())
  other 1F = 0F , 2F , (λ ()) , (λ ()) , (λ ())
  other (Fin.suc (Fin.suc _)) = 0F , 1F , (λ ()) , (λ ()) , (λ ())

  cover-three : ∀ (s i j : Fin 3) → i ≢ j → i ≢ s → j ≢ s → ∀ k → k ≢ s → k ≡ i ⊎ k ≡ j
  cover-three = toWitness {a? = all? λ s → all? λ i → all? λ j →
    ¬? (i ≟ j) →? ¬? (i ≟ s) →? ¬? (j ≟ s) →? (all? λ k → ¬? (k ≟ s) →? (k ≟ i ⊎? k ≟ j))} tt

  third : ∀ (i j : Fin 3) → i ≢ j → ∃ λ s → ∀ k → k ≢ s → k ≡ i ⊎ k ≡ j
  third = toWitness {a? = all? λ i → all? λ j → ¬? (i ≟ j) →? (any? λ s →
    all? λ k → ¬? (k ≟ s) →? (k ≟ i ⊎? k ≟ j))} tt

  two : ∀ s t → ∃₂ λ (i j : Fin 4) → i ≢ j × i ≢ s × i ≢ t × j ≢ s × j ≢ t
  two = toWitness {a? = all? λ s → all? λ t → any? λ i → any? λ j →
    ¬? (i ≟ j) ×? ¬? (i ≟ s) ×? ¬? (i ≟ t) ×? ¬? (j ≟ s) ×? ¬? (j ≟ t)} tt

  rest : ∀ (i j : Fin 4) → i ≢ j → ∃₂ λ s t → ∀ k → k ≢ s → k ≢ t → k ≡ i ⊎ k ≡ j
  rest = toWitness {a? = all? λ i → all? λ j → ¬? (i ≟ j) →? (any? λ s → any? λ t →
    all? λ k → ¬? (k ≟ s) →? ¬? (k ≟ t) →? (k ≟ i ⊎? k ≟ j))} tt

module Three {n : ℕ} (w : Fin 3 → ℕ) (q : ∀ i → Fin n → Fin (w i)) (m : ℕ) where
  open Redundancy w q m

  basis : AnyTwo → ∀ s → One.Basis s
  basis ok s = let i , j , ne , a , b = other s in i , j , a , b , ok i j ne

  -- Every choice of suspect works for every packet, even after a
  -- detected error. No amount of inspection of these figures locates it.
  every-suspect : (∀ i j → i ≢ j → w i + w j ≡ n + 1) → AnyTwo →
    ∀ x s → ∃ λ b → One.Fits s b x
  every-suspect size ok x s =
    let i , j , ne , l′ , r′ = other s
        b , l , r = Pair.tight i j (size i j ne) (ok i j ne) (x i) (x j)
    in b , λ k a → Pair.either i j b x l r k (cover-three s i j ne l′ r′ k a)

  detects : AnyTwo → One.Detects
  detects ok = One.detects (basis ok)

  necessary : Faithful → One.Detects → ∀ i j → i ≢ j → Pair.Reads i j
  necessary faithful detect i j ne b c l r = let s , cover = third i j ne in
    Equivalence.to (One.detection faithful) detect s b c λ k a _ → Pair.either i j b (send c) l r k (cover k a)

  exact : Faithful → ∀ a → a ≢ replicate m 0 → One.Detects ⇔ AnyTwo
  exact faithful a nz = mk⇔ (λ ok i j ne → Equivalence.to (Pair.exact i j a nz)
    (necessary faithful ok i j ne)) detects

module Four {n : ℕ} (w : Fin 4 → ℕ) (q : ∀ i → Fin n → Fin (w i)) (m : ℕ) where
  open Redundancy w q m

  basis : AnyTwo → ∀ s → One.Basis s
  basis ok s = let i , j , ne , a , b = other s in i , j , a , b , ok i j ne

  corrects : AnyTwo → One.Corrects
  corrects ok = Equivalence.from One.correction λ s t b c eq →
    let i , j , ne , a , a′ , z , z′ = two s t
    in Pair.reads i j (ok i j ne) b c (eq i a a′) (eq j z z′)

  necessary : One.Corrects → ∀ i j → i ≢ j → Pair.Reads i j
  necessary correct i j ne b c l r = let s , t , cover = rest i j ne in
    Equivalence.to One.correction correct s t b c λ k a z → Pair.either i j b (send c) l r k (cover k a z)

  exact : ∀ a → a ≢ replicate m 0 → One.Corrects ⇔ AnyTwo
  exact a nz = mk⇔ (λ ok i j ne → Equivalence.to (Pair.exact i j a nz) (necessary ok i j ne)) corrects
