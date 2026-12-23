{-# OPTIONS --safe #-}

module Pacioli.CrossCheck where

open import Algebra.Bundles using (AbelianGroup)
open import Data.Bool.Base using (Bool; true)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Integer.Base using (ℤ; +_)
open import Data.List.Base using (List; length; lookup; map; filterᵇ; allFin)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.String.Base using (String)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Base using (_∘_)
open import Function.Bundles using (Equivalence)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no; does; True; toWitness)

open import Pacioli.Adjustments using (module Adjustments)
open import Pacioli.Forest using (module Forest)
open import Pacioli.Geometry using (module Geometry)
open import Pacioli.Ledger using (module Bookkeeping)
open import Pacioli.Reconciliation using (module Reconciliation)
open import Pacioli.Reporting using (module Reporting)
open import Pacioli.Reports public

module CrossCheck {source : Chart} (first second : Report source) where
  open Books source
  open Name using (index)
  open Forest using (none)
  module X = View first
  module Y = View second
  module Shape = Geometry X.bucket Y.bucket
  module Net = Shape.Balances (length (Chart.units source))

  private
    accounts = Chart.accounts source
    n = length accounts; m = length (Chart.units source)
    module L = Bookkeeping m n
    module G = AbelianGroup L.R.P.abelianGroup
    module Iso = L.R.ToℤᵛGroup.IsGroupIsomorphism
    module Q = Reconciliation m X.bucket
    module R = Reconciliation m Y.bucket
    module Plan = Q.Using X.representative X.covers
    open Adjustments source X.bucket
    open Reporting m
    normal = Account.normal ∘ lookup accounts
    reading = L.R.reading-iso ∘ normal

    names : (Fin n → Bool) → List String
    names p = map (Account.name ∘ lookup accounts) (filterᵇ p (allFin n))

  -- All the balances that can move, versus a smallest set to retain.
  ambiguous recommended : List String
  ambiguous = names (does ∘ Shape.Graph.detour? none)
  recommended = names Shape.pins

  Determined : AccountName → Commodity → Set
  Determined a u = ∀ js ks → X.Agreement js ks → Y.Agreement js ks → balance js a u ≡ balance ks a u

  record Counterexample (a : AccountName) (u : Commodity) : Set where
    constructor witness
    field
      journal : Journal
      silent-left : X.Agreement journal []
      silent-right : Y.Agreement journal []
      moved : balance journal a u ≡ + 1

  private
    unit : Fin m → L.R.IntVector
    unit u j with u ≟ j
    ... | yes _ = + 1
    ... | no _ = + 0

    one : ∀ u → unit u u ≡ + 1
    one u with u ≟ u
    ... | yes _ = refl
    ... | no ne = ⊥-elim (ne refl)

    -- Realise the invisible transaction as ordinary transfers within
    -- the first report. Only the completed journal need fool the second.
    example : ∀ i u → Shape.Graph.Detour none i → Counterexample (named i) (named u)
    example i u w = witness js (Equivalence.to (X.agreement js []) left)
      (Equivalence.to (Y.agreement js []) right)
      (trans (Iso.⟦⟧-cong (reading i) {L.entries (close js) i} {a} (G.trans (end-at i) H.amount) u)
        (trans (L.R.read-encode (normal i) (unit u) u) (one u)))
      where
      a = L.R.encodeVector (normal i) (unit u)
      module H = Net.Hidden none i refl w a
      ts = Plan.plan (close []) H.book
      js = issue "test" "Hidden movement" ts
      start : Q.SameReport (close []) H.book
      start j = G.trans (G.reflexive (collect-ε X.bucket j)) (G.sym (H.silent-left j))
      end-at : ∀ j → L.entries (close js) j G.≈ H.change j
      end-at j = G.trans (G.reflexive (issued "test" "Hidden movement" [] ts j))
        (Plan.sufficient (close []) H.book start j)
      left : Q.SameReport (close js) (close [])
      left j = G.trans (collect-net X.bucket (L.entries (close js)) H.change end-at j) (G.sym (start j))
      right : R.SameReport (close js) (close [])
      right j = G.trans (collect-net Y.bucket (L.entries (close js)) H.change end-at j)
        (G.trans (H.silent-right j) (G.sym (G.reflexive (collect-ε Y.bucket j))))

  audit : ∀ a u → Determined a u ⊎ Counterexample a u
  audit (named i) (named u) with Shape.Graph.detour? none i
  ... | yes w = inj₂ (example i u w)
  ... | no cut = inj₁ λ js ks x y → Iso.⟦⟧-cong (reading i)
    {L.entries (close js) i} {L.entries (close ks) i}
    (Net.bridge none i cut (close js) (close ks) (Equivalence.from (X.agreement js ks) x)
      (Equivalence.from (Y.agreement js ks) y) (λ _ ())) u

  explain : AccountName → Commodity → List String
  explain a u with audit a u
  ... | inj₁ _ = "The two reports determine this balance." ∷ []
  ... | inj₂ c = daybook (Counterexample.journal c)

  compatible? : ∀ x y → Dec (Net.Compatible (X.close x) (Y.close y))
  compatible? x y = Net.compatible? (X.close x) (Y.close y)

  Receipt : Set
  Receipt = ∀ (a : AccountName) → Shape.pins (index a) ≡ true → Commodity → ℤ

  save : Journal → Receipt
  save js a _ = balance js a

  private
    encode : Receipt → Net.Receipt
    encode saved i h = L.R.encodeVector (normal i) (saved (named i) h ∘ named)

  -- Only net balances are reconstructed. Do not present the solver's
  -- working columns as evidence of historical turnover.
  module From (x : X.Journal) (y : Y.Journal) {{ok : True (compatible? x y)}} where
    private
      module F = Net.Fibre (X.close x) (Y.close y) (toWitness {a? = compatible? x y} ok)
      book = F.rebuild ∘ encode

    restore : Receipt → AccountName → Commodity → ℤ
    restore saved (named i) (named j) = L.R.readVector (normal i) (L.entries (book saved) i) j

    fits : ∀ saved → Net.Fits (book saved) (X.close x) (Y.close y)
    fits saved = F.fits (encode saved)

    recovers : ∀ js → Net.Fits (close js) (X.close x) (Y.close y) →
      ∀ a u → restore (save js) a u ≡ balance js a u
    recovers js (p , q) (named i) (named u) = Iso.⟦⟧-cong (reading i)
      {L.entries b i} {L.entries (close js) i} (Net.complete i b (close js)
        (λ j → G.trans (proj₁ (fits saved) j) (G.sym (p j)))
        (λ j → G.trans (proj₂ (fits saved) j) (G.sym (q j)))
        (λ j h → G.trans (F.reads-back (encode saved) j h) (L.R.encode-read (normal j) (L.entries (close js) j)))) u
      where saved = save js; b = book saved

  projected : ∀ js → Net.Fits (close js) (X.close (X.project js)) (Y.close (Y.project js))
  projected js = (λ i → G.reflexive (X.project-close js i)) , (λ j → G.reflexive (Y.project-close js j))
