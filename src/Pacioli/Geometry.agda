{-# OPTIONS --safe #-}

module Pacioli.Geometry where

open import Algebra.Bundles using (AbelianGroup)
open import Data.Bool.Base using (true; false)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_; splitAt; join)
open import Data.Fin.Properties using (_≟_; all?; ↑ˡ-injective; ↑ʳ-injective; splitAt-↑ˡ; splitAt-↑ʳ; join-splitAt)
open import Data.Nat.Base using (ℕ; _+_; _≤_)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Vec.Base using (replicate)
import Data.Vec.Properties as Vec
open import Function.Base using (_∘_)
open import Function.Bundles using (_⇔_; mk⇔; Equivalence)
open import Relation.Binary.PropositionalEquality.Core as Eq using (_≡_; _≢_; cong)
open import Relation.Nullary.Decidable as Dec using (Dec; decidable-stable)
open import Relation.Nullary.Negation.Core using (¬_)

open import Pacioli.Accounting using (module Accounting)
open import Pacioli.Core using (DB)
open import Pacioli.Forest using (module Forest)
open import Pacioli.Incidence using (module Incidence)
open import Pacioli.Ledger using (module Bookkeeping)
open import Pacioli.Reconciliation using (module Reconciliation)
open import Pacioli.Reporting using (module Reporting)
open import Pacioli.Transfers using (module Transfers)

-- One vertex per report line, one edge per detailed account. The two
-- copies of a line are distinct even if their names happen to agree.
module Geometry {n k l : ℕ} (q : Fin n → Fin k) (r : Fin n → Fin l) where
  open Forest using (module Survey; Mask; none; count)

  left : Fin k → Fin (k + l)
  left = _↑ˡ l

  right : Fin l → Fin (k + l)
  right = k ↑ʳ_

  private
    apart : ∀ i j → left i ≢ right j
    apart i j eq = absurd (Eq.trans (Eq.sym (splitAt-↑ˡ k i l))
      (Eq.trans (cong (splitAt k) eq) (splitAt-↑ʳ k l j)))
      where absurd : inj₁ i ≢ inj₂ j; absurd ()

    s = left ∘ q
    t = right ∘ r

  module Graph = Survey s t
  module Plan = Graph.With none
  open Plan public using (components; pins; size)

  -- The report that can be read on either side, by component.
  fromLeft = Plan.label ∘ left
  fromRight = Plan.label ∘ right
  common = fromLeft ∘ q

  shared : ∀ i → common i ≡ fromRight (r i)
  shared i = Plan.same i Eq.refl

  Connected : Set
  Connected = ∀ a b → Plan.label a ≡ Plan.label b

  -- Compare component names once, rather than scanning the whole
  -- chart again for each pair of vertices. Every name has a base.
  connected? : Dec Connected
  connected? = Dec.map′ (λ one a b → one (Plan.label a) (Plan.label b))
    (λ same i j → Eq.trans (Eq.sym (Plan.section i))
      (Eq.trans (same (Plan.base i) (Plan.base j)) (Plan.section j)))
    (all? λ (i : Fin components) → all? λ j → i ≟ j)

  module Balances (m : ℕ) where
    open Incidence m
    open Bookkeeping m n using (Ledger; ledger; entries)
    open Reporting m
    private
      module A = Accounting m n
      module X = Bookkeeping m k
      module Y = Bookkeeping m l
      module Q = Reconciliation m q
      module R = Reconciliation m r
      module B = On s t
      module S = B.Solve none
      open AbelianGroup A.P.abelianGroup renaming (Carrier to T)
      open import Algebra.Properties.AbelianGroup A.P.abelianGroup
        using (x≈y⇒x∙y⁻¹≈ε; ⁻¹-injective) renaming (//-cong₂ to subtract)
      open import Algebra.Properties.Monoid.Sum monoid using (sum-cong-≋)

    Fits : Ledger → X.Ledger → Y.Ledger → Set
    Fits b x y = (collect q (entries b) ≃ X.entries x) × (collect r (entries b) ≃ Y.entries y)

    Compatible : X.Ledger → Y.Ledger → Set
    Compatible x y = collect fromLeft (X.entries x) ≃ collect fromRight (Y.entries y)

    compatible? : ∀ x y → Dec (Compatible x y)
    compatible? x y = all? λ j → Vec.≡-dec ℕ._≟_ _ _

    private
      -- Negate the right side only to orient the incidence calculation.
      -- Reading back out restores the original debit/credit convention.
      pair : Row k → Row l → Row (k + l)
      pair f g = collect left f ⊖ collect right g

      pair-cong : ∀ f g h u → f ≃ h → g ≃ u → pair f g ≃ pair h u
      pair-cong f g h u a b j = subtract (collect-net left f h a j) (collect-net right g u b j)

      first : ∀ f g i → pair f g (left i) ≈ f i
      first f g i = trans (subtract (reflexive (collect-singleton left f i (↑ˡ-injective l i)))
        (reflexive (collect-miss right g (left i) (λ j → apart i j ∘ Eq.sym)))) (identityʳ _)

      second : ∀ f g j → pair f g (right j) ≈ g j ⁻¹
      second f g j = trans (subtract (reflexive (collect-miss left f (right j) (λ i → apart i j)))
        (reflexive (collect-singleton right g j (↑ʳ-injective k j)))) (identityˡ _)

      regroup : ∀ f → B.∂ f ≃ pair (collect q f) (collect r f)
      regroup f j = sym (subtract (reflexive (collect-∘ q left f j)) (reflexive (collect-∘ r right f j)))

      unpack : ∀ f x y → B.∂ f ≃ pair x y → (collect q f ≃ x) × (collect r f ≃ y)
      unpack f x y eq = (λ i → trans (sym (first u w i)) (trans (both (left i)) (first x y i))) ,
        λ j → ⁻¹-injective (trans (sym (second u w j)) (trans (both (right j)) (second x y j)))
        where
        u = collect q f; w = collect r f
        both : pair (collect q f) (collect r f) ≃ pair x y
        both j = trans (sym (regroup f j)) (eq j)

      same : ∀ b c → Q.SameReport b c → R.SameReport b c → B.∂ (entries b) ≃ B.∂ (entries c)
      same b c a d j = trans (regroup (entries b) j)
        (trans (pair-cong (collect q f) (collect r f) (collect q g) (collect r g) a d j)
          (sym (regroup (entries c) j)))
        where f = entries b; g = entries c

      balance : ∀ f x → collect q f ≃ X.entries x → A.Balanced f
      balance f x eq = trans (sym (reflexive (total-collect q f)))
        (trans (sum-cong-≋ {x = collect q f} {y = X.entries x} eq) (X.balanced x))

      left-sum : ∀ f → collect fromLeft (collect q f) ≃ collect common f
      left-sum f j = reflexive (collect-∘ q fromLeft f j)

      right-sum : ∀ f → collect fromRight (collect r f) ≃ collect common f
      right-sum f j = reflexive (Eq.trans (collect-∘ r fromRight f j) (Eq.sym (collect-map shared f j)))

    necessary : ∀ b x y → Fits b x y → Compatible x y
    necessary b x y (a , d) j = trans (sym (collect-net fromLeft (collect q f) (X.entries x) a j))
      (trans (left-sum f j) (trans (sym (right-sum f j)) (collect-net fromRight (collect r f) (Y.entries y) d j)))
      where f = entries b

    -- A receipt is indexed only by the selected accounts. No caller
    -- has to supply the forgotten balances, even as dummy arguments.
    Receipt : Set
    Receipt = ∀ i → pins i ≡ true → T

    save : Ledger → Receipt
    save b i _ = entries b i

    private
      fill : ∀ b → (b ≡ true → T) → T
      fill false _ = ε
      fill true a = a Eq.refl

      filled : ∀ b a (h : b ≡ true) → fill b a ≈ a h
      filled true a Eq.refl = refl

      seed : Receipt → Row n
      seed a i = fill (pins i) (a i)

      demand : X.Ledger → Y.Ledger → Row (k + l)
      demand x y = pair (X.entries x) (Y.entries y)

      feasible : ∀ x y → Compatible x y → ∀ f → S.Compatible (demand x y) f
      feasible x y ok f j = trans (collect-⊖ Plan.label (demand x y) (B.∂ f) j)
        (x≈y⇒x∙y⁻¹≈ε (trans zero (sym (B.components-zero none f (λ _ ()) j))))
        where
        u = X.entries x; w = Y.entries y
        zero = trans (collect-⊖ Plan.label (collect left u) (collect right w) j)
          (x≈y⇒x∙y⁻¹≈ε (trans (reflexive (collect-∘ left Plan.label u j))
            (trans (ok j) (sym (reflexive (collect-∘ right Plan.label w j))))))

    -- Every choice of the missing coordinates gives exactly one book,
    -- up to net equality. The solver may introduce cancelling turnover.
    module Fibre (x : X.Ledger) (y : Y.Ledger) (ok : Compatible x y) where
      private
        row = S.solve (demand x y) ∘ seed
        projects = λ a → unpack (row a) (X.entries x) (Y.entries y)
          (S.sufficient (demand x y) (seed a) (feasible x y ok (seed a)))

      rebuild : Receipt → Ledger
      rebuild a = ledger (row a) (balance (row a) x (proj₁ (projects a)))

      fits : ∀ a → Fits (rebuild a) x y
      fits = projects

      reads-back : ∀ a i h → save (rebuild a) i h ≈ a i h
      reads-back a i h = trans (S.keeps (demand x y) (seed a) i h) (filled (pins i) (a i) h)

      recovers : ∀ b → Fits b x y → entries (rebuild (save b)) ≃ entries b
      recovers b (u , w) = B.unique pins (Graph.forest none) (row a) (entries b) (reads-back a)
        (same (rebuild a) b (λ i → trans (proj₁ (fits a) i) (sym (u i)))
          (λ j → trans (proj₂ (fits a) j) (sym (w j))))
        where a = save b

    compatibility : ∀ x y → Compatible x y ⇔ (∃ λ b → Fits b x y)
    compatibility x y = mk⇔ (λ ok → Fibre.rebuild x y ok zero , Fibre.fits x y ok zero)
      (λ { (b , fits) → necessary b x y fits })
      where zero : Receipt; zero _ _ = ε

    join? : ∀ x y → Dec (∃ λ b → Fits b x y)
    join? x y = Dec.map (compatibility x y) (compatible? x y)

    -- A common answer need not be a sum. If it can be read from either
    -- report alone, comparing through a third book forces it to depend
    -- only on the shared components.
    module Question {Answer : Set} (ask : Ledger → Answer) where
      Reads : ∀ {h} → (Fin n → Fin h) → Set
      Reads p = ∀ b c → Reconciliation.SameReport m p b c → ask b ≡ ask c

      intersection : (Reads q × Reads r) ⇔ Reads common
      intersection = mk⇔ forward (λ read →
        (λ b c eq → read b c (through q fromLeft left-sum b c eq)) ,
        (λ b c eq → read b c (through r fromRight right-sum b c eq)))
        where
        through : ∀ {h} (u : Fin n → Fin h) (v : Fin h → Fin components) →
          (∀ f → collect v (collect u f) ≃ collect common f) →
          ∀ b c → Reconciliation.SameReport m u b c → Reconciliation.SameReport m common b c
        through u v sums b c eq j = trans (sym (sums (entries b) j))
          (trans (collect-net v (collect u (entries b)) (collect u (entries c)) eq j) (sums (entries c) j))

        forward : Reads q × Reads r → Reads common
        forward (a , d) b c eq = Eq.trans (a b mid (λ i → sym (proj₁ fits i))) (d mid c (proj₂ fits))
          where
          x = Along.ledger q b; y = Along.ledger r c
          ok : Compatible x y
          ok j = trans (left-sum (entries b) j) (trans (eq j) (sym (right-sum (entries c) j)))
          witness = Equivalence.to (compatibility x y) ok
          mid = proj₁ witness; fits = proj₂ witness

    -- Cycles witness failure even on the subgroup of balanced books.
    -- The discrepancy is an actual transaction, usable in a journal.
    module Hidden (p : Mask n) (i : Fin n) (free : p i ≡ false) (w : Graph.Detour p i) (a : T) where
      open B.Circuit p i free w a public using (change; amount; untouched)
      private
        zeroX = X.ledger blank (Accounting.total-ε m k k)
        quiet = unpack change blank blank λ j → trans (B.Circuit.invisible p i free w a j)
          (sym (x≈y⇒x∙y⁻¹≈ε (trans (reflexive (collect-ε left j)) (sym (reflexive (collect-ε right j))))))

      silent-left : collect q change ≃ blank
      silent-left = proj₁ quiet

      silent-right : collect r change ≃ blank
      silent-right = proj₂ quiet

      transaction : A.Tx
      transaction = change , balance change zeroX silent-left

      book : Ledger
      book = ledger change (proj₂ transaction)

    Reads : Mask n → Fin n → Set
    Reads p i = ∀ b c → Q.SameReport b c → R.SameReport b c → Agree p (entries b) (entries c) →
      entries b i ≈ entries c i

    bridge : ∀ p i → ¬ Graph.Detour p i → Reads p i
    bridge p i cut b c u v agree = B.fixed p i cut (entries b) (entries c) agree (same b c u v)

    Determines : Mask n → Set
    Determines p = ∀ i → Reads p i

    sufficient : ∀ p → Graph.Acyclic p → Determines p
    sufficient p tree i b c a d agree = B.unique p tree (entries b) (entries c) agree (same b c a d) i

    complete : Determines pins
    complete = sufficient pins (Graph.forest none)

    Independent : Set
    Independent = ∀ x y → ∃ λ b → Fits b x y

    independent : Connected → Independent
    independent connected x y = Equivalence.to (compatibility x y) λ j → trans
      (pooled fromLeft (λ i a → connected (left i) (left a)) (X.entries x) (X.balanced x) j)
      (sym (pooled fromRight (λ i a → connected (right i) (right a)) (Y.entries y) (Y.balanced y) j))

    -- In zero commodities all balances agree. For the converses it
    -- suffices to be able to post one fixed nonzero amount.
    module Probe (a : A.Amount) (nonzero : a ≢ replicate m 0) where
      private
        empty = ledger blank (A.total-ε n)

      ambiguity : ∀ p i → p i ≡ false → Graph.Detour p i → ¬ Reads p i
      ambiguity p i free w read = nonzero (A.P.∙-cancelʳ (replicate m 0) a (replicate m 0)
        (trans (sym H.amount) (read H.book empty
          (λ j → trans (H.silent-left j) (sym (reflexive (collect-ε q j))))
          (λ j → trans (H.silent-right j) (sym (reflexive (collect-ε r j)))) H.untouched)))
        where module H = Hidden p i free w (A.P.embed DB a)

      local : ∀ p i → p i ≡ false → Reads p i ⇔ (¬ Graph.Detour p i)
      local p i free = mk⇔ (λ read w → ambiguity p i free w read) (bridge p i)

      recovery : ∀ p → Determines p ⇔ Graph.Acyclic p
      recovery p = mk⇔ (λ all i free w → ambiguity p i free w (all i)) (sufficient p)

      minimum : ∀ p → Determines p → count pins ≤ count p
      minimum p all = Graph.minimal p (Equivalence.to (recovery p) all)

      -- Try one transfer in one report while the other stays empty.
      -- Both endpoints must belong to the same component. A single
      -- source account then connects the two sides.
      independence : Fin n → Independent ⇔ Connected
      independence anchor = mk⇔ forward independent
        where
        forward : Independent → Connected
        forward all u v = Eq.trans (one u) (Eq.sym (one v))
          where
          fits : ∀ x y → Compatible x y
          fits x y = Equivalence.from (compatibility x y) (all x y)

          pool : ∀ {h} (p : Fin h → Fin components) i j →
            collect p (Accounting.swapRow m h a i j) ≃ blank → p i ≡ p j
          pool p i j eq = decidable-stable (p i ≟ p j) λ ne → nonzero (Transfers.external a (p i) (p j) ne
            (trans (sym (reflexive (collect-swap p a i j (p i)))) (eq (p i))))

          onLeft : ∀ i → fromLeft i ≡ common anchor
          onLeft i = pool fromLeft i (q anchor) λ j → trans (fits x y j) (reflexive (collect-ε fromRight j))
            where
            x = X.ledger (Accounting.swapRow m k a i (q anchor)) (Accounting.swapBalanced m k a i (q anchor))
            y = Y.ledger blank (Accounting.total-ε m l l)

          onRight : ∀ i → fromRight i ≡ common anchor
          onRight i = Eq.trans (pool fromRight i (r anchor) λ j →
            trans (sym (fits x y j)) (reflexive (collect-ε fromLeft j))) (Eq.sym (shared anchor))
            where
            x = X.ledger blank (Accounting.total-ε m k k)
            y = Y.ledger (Accounting.swapRow m l a i (r anchor)) (Accounting.swapBalanced m l a i (r anchor))

          one : ∀ j → Plan.label j ≡ common anchor
          one j = Eq.trans (cong Plan.label (Eq.sym (join-splitAt k l j))) (side (splitAt k j))
            where
            side : ∀ z → Plan.label (join k l z) ≡ common anchor
            side (inj₁ i) = onLeft i
            side (inj₂ i) = onRight i
