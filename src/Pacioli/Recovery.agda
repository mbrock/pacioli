{-# OPTIONS --safe #-}

module Pacioli.Recovery where

open import Algebra.Bundles using (AbelianGroup)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F)
open import Data.Fin.Properties using (_≟_)
open import Data.Integer.Base using (ℤ)
open import Data.List.Base using (length; lookup)
open import Data.Maybe.Base using (Maybe; nothing; just)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (∃; ∃₂; _,_; proj₁; proj₂)
open import Data.String.Base using (String)
import Data.Vec.Functional as V
open import Function.Base using (_∘_)
open import Function.Bundles using (_⇔_; mk⇔; Equivalence)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; cong; subst)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no; True; toWitness; decidable-stable)
open import Relation.Nullary.Negation.Core using (¬_)

open import Pacioli.Adjustments using (module Adjustments)
open import Pacioli.Ledger using (module Bookkeeping)
open import Pacioli.Reconciliation using (module Reconciliation)
open import Pacioli.Redundancy using (module Redundancy; module Three; module Four)
open import Pacioli.Reporting using (module Reporting)
open import Pacioli.Reports public

-- Each sheet has its own chart. The checks use its net figures, so a
-- hand-written summary works as well as a projection of the daybook.
module Folder {source : Chart} {d : ℕ} (reports : Fin d → Report source) where
  width = length ∘ Report.destinations ∘ reports
  bucket = Report.bucket ∘ reports
  units = length (Chart.units source)
  module Code = Redundancy width bucket units

  Checked = True Code.anyTwo?

  checked-layout : Checked → Code.AnyTwo
  checked-layout = toWitness {a? = Code.anyTwo?}

  Packet : Set
  Packet = ∀ i → View.Journal (reports i)

  net : Packet → Code.Packet
  net x i = View.close (reports i) (x i)

  Agrees : Fin d → Books.Journal source → Packet → Set
  Agrees s js x = ∀ i → i ≢ s → View.SameBalances (reports i) (View.project (reports i) js) (x i)

  fits : ∀ s js x → Agrees s js x → Code.One.Fits s (Books.close source js) (net x)
  fits s js x same i ne j = G.trans (G.reflexive (R.project-close js j))
    (Equivalence.from (R.same-balances (R.project js) (x i)) (same i ne) j)
    where
    module R = View (reports i)
    module G = AbelianGroup (Bookkeeping.R.P.abelianGroup units (width i))

  read : Bookkeeping.Ledger units (length (Chart.accounts source)) →
    Books.AccountName source → Books.Commodity source → ℤ
  read b (named i) (named j) = L.decode (Account.normal ∘ lookup (Chart.accounts source)) (L.entries b) i j
    where module L = Bookkeeping units (length (Chart.accounts source))

module Detect {source : Chart} (p q r : Report source)
  {{ok : Folder.Checked (p V.∷ q V.∷ r V.∷ V.[])}} where
  open Folder (p V.∷ q V.∷ r V.∷ V.[]) public
  private
    module Test = Three width bucket units
    clear = checked-layout ok

  file : View.Journal p → View.Journal q → View.Journal r → Packet
  file a b c 0F = a
  file a b c 1F = b
  file a b c 2F = c

  detects : Code.One.Detects
  detects = Test.detects clear

  consistent? : ∀ x → Dec (Code.Consistent (net x))
  consistent? x = Code.consistent? 0F 1F (clear 0F 1F (λ ())) (net x)

  without? : ∀ x s → Dec (∃ λ b → Code.One.Fits s b (net x))
  without? x s = Code.One.explain? s (Test.basis clear s) (net x)

  -- A conditional reconstruction, not a diagnosis.
  assuming : ∀ x s → {{possible : True (without? x s)}} →
    Books.AccountName source → Books.Commodity source → ℤ
  assuming x s {{possible}} = read (proj₁ (toWitness {a? = without? x s} possible))

-- Reconcile a received sheet against a balanced target. Route the
-- differences through one named line. Their grand total must be zero.
private module Patch (book : Chart) (via : Books.AccountName book) where
  open Books book
  m = length (Chart.units book)
  n = length (Chart.accounts book)
  all : Fin n → Fin 1
  all _ = 0F
  module L = Bookkeeping m n
  module G = AbelianGroup L.R.P.abelianGroup
  module Plan = Reconciliation.Using m all (λ _ → Name.index via) (λ { 0F → refl })
  open Adjustments book all

  patch : String → String → Journal → L.Ledger → Journal
  patch date memo js target = issue date memo (Plan.plan (close js) target)

  applied : ∀ date memo js target i →
    L.entries (close (js ++ patch date memo js target)) i G.≈ L.entries target i
  applied date memo js target i = G.trans (G.reflexive (issued date memo js (Plan.plan b target) i))
    (Plan.sufficient b target (λ j → G.trans (zero b j) (G.sym (zero target j))) i)
    where
    b = close js
    zero = λ c → Reporting.pooled m all (λ _ _ → refl) (L.entries c) (L.balanced c)

module Correct {source : Chart} (p q r t : Report source)
  {{ok : Folder.Checked (p V.∷ q V.∷ r V.∷ t V.∷ V.[])}} where
  open Folder (p V.∷ q V.∷ r V.∷ t V.∷ V.[]) public
  private
    reports = p V.∷ q V.∷ r V.∷ t V.∷ V.[]
    module Test = Four width bucket units
    module L = Bookkeeping units (length (Chart.accounts source))
    module G = AbelianGroup L.R.P.abelianGroup
    module Iso = L.R.ToℤᵛGroup.IsGroupIsomorphism
    clear = checked-layout ok
    open Books source
    open Reporting units

  file : View.Journal p → View.Journal q → View.Journal r → View.Journal t → Packet
  file a b c d 0F = a
  file a b c d 1F = b
  file a b c d 2F = c
  file a b c d 3F = d

  recover? : ∀ x → Dec (∃₂ λ s b → Code.One.Fits s b (net x))
  recover? x = Code.One.decode? (Test.basis clear) (net x)

  module Solution (x : Packet) (suspect : Fin 4) (b : L.Ledger) (found : Code.One.Fits suspect b (net x)) where
    private
      correct = λ s js same → Test.corrects clear suspect s b (close js) (net x) found (fits s js x same)

      projects : ∀ s js → Agrees s js x → ∀ i j → Bookkeeping.entries (Code.send b i) j G.≈
        Bookkeeping.entries (net (λ k → View.project (reports k) js) i) j
      projects s js same i j = G.trans
        (collect-net (bucket i) (L.entries b) (L.entries (close js)) (correct s js same) j)
        (G.reflexive (View.project-close (reports i) js j))

      flag : Dec (Code.Matches b (net x) suspect) → Maybe (Fin 4)
      flag (yes _) = nothing
      flag (no _) = just suspect

      locate : ∀ i → ¬ Code.Matches b (net x) i → suspect ≡ i
      locate i diff = sym (decidable-stable (i ≟ suspect) (diff ∘ found i))

      marked : ∀ test i → flag test ≡ just i ⇔ (¬ Code.Matches b (net x) i)
      marked (yes ok) i = mk⇔ (λ ())
        (λ bad → ⊥-elim (bad (subst (Code.Matches b (net x)) (locate i bad) ok)))
      marked (no bad) i = mk⇔ (λ { refl → bad }) (cong just ∘ locate i)

    -- The search also succeeds on a clean packet. Its first successful
    -- omission is a discrepancy only when that sheet actually disagrees.
    discrepancy : Maybe (Fin 4)
    discrepancy = flag (Code.matches? b (net x) suspect)

    flags : ∀ s js → Agrees s js x → ∀ i → discrepancy ≡ just i ⇔
      (¬ View.SameBalances (reports i) (View.project (reports i) js) (x i))
    flags s js same i = mk⇔
      (λ mark eq → Equivalence.to test mark λ j → G.trans (projects s js same i j) (Equivalence.from readout eq j))
      (λ bad → Equivalence.from test λ eq → bad (Equivalence.to readout λ j →
        G.trans (G.sym (projects s js same i j)) (eq j)))
      where
      test = marked (Code.matches? b (net x) suspect) i
      readout = View.same-balances (reports i) (View.project (reports i) js) (x i)

    restore : AccountName → Commodity → ℤ
    restore = read b

    recovers : ∀ s js → Agrees s js x → ∀ a u → restore a u ≡ balance js a u
    recovers s js same (named i) (named j) = Iso.⟦⟧-cong (L.R.reading-iso normal)
      {L.entries b i} {L.entries (close js) i} (correct s js same i) j
      where normal = Account.normal (lookup (Chart.accounts source) i)

    -- Append the repair to a report, never to the source journal.
    module Sheet (i : Fin 4) (via : View.AccountName (reports i)) where
      private
        module R = View (reports i)
        module P = Patch R.target via
        goal = Code.send b i

      adjustment : String → String → R.Journal
      adjustment date memo = P.patch date memo (x i) goal

      repaired : ∀ s js → Agrees s js x → ∀ date memo →
        R.SameBalances (x i ++ adjustment date memo) (R.project js)
      repaired s js same date memo = Equivalence.to (R.same-balances (x i ++ adjustment date memo) (R.project js))
        λ j → G.trans (P.applied date memo (x i) goal j) (projects s js same i j)

  module From (x : Packet) {{possible : True (recover? x)}} where
    private answer = toWitness {a? = recover? x} possible
    open Solution x (proj₁ answer) (proj₁ (proj₂ answer)) (proj₂ (proj₂ answer)) public
