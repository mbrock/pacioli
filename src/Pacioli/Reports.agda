{-# OPTIONS --safe #-}

module Pacioli.Reports where

open import Algebra.Bundles using (AbelianGroup)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_; all?)
open import Data.List.Base using (List; length; map; filter)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-++⁺ʳ)
open import Data.List.NonEmpty.Base as NE public using (_∷_; [_])
open import Data.List.Relation.Binary.Pointwise.Base using (Pointwise; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
import Data.Nat.Base as ℕ
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String)
open import Function.Base using (id; _∘_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≗_; refl; sym; trans; cong₂)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no; True; toWitness)
open import Relation.Nullary.Negation.Core using (¬_)

open import Pacioli.Accounting using (module Accounting)
open import Pacioli.Adjustments using (module Adjustments)
open import Pacioli.Journal public
open import Pacioli.Ledger using (module Bookkeeping)
open import Pacioli.Reconciliation using (module Reconciliation)
open import Pacioli.Reporting using (module Reporting)

open Name using (index)

record Group (source : Chart) : Set where
  constructor group
  field
    title : String
    normal : Orientation
    members : NE.List⁺ (Books.AccountName source)

private
  singleton? : ∀ {A : Set} (xs : List A) → Dec (∃ λ x → xs ≡ x ∷ [])
  singleton? [] = no λ { (_ , ()) }
  singleton? (x ∷ []) = yes (x , refl)
  singleton? (_ ∷ _ ∷ _) = no λ { (_ , ()) }

  only : ∀ {A : Set} {xs : List A} {x y} → xs ≡ x ∷ [] → y ∈ xs → x ≡ y
  only refl (here eq) = sym eq
  only refl (there ())

  module _ {source : Chart} where
    AccountId = Fin (length (Chart.accounts source))

    headings : List (Group source) → List Account
    headings = map λ g → account (Group.title g) (Group.normal g)

    Line : List (Group source) → Set
    Line gs = Fin (length (headings gs))

    -- Keep repetitions, even two occurrences on the same line.
    hits : ∀ {k} → Group source → AccountId → List (Fin (ℕ.suc k))
    hits g i = map (λ _ → zero) (filter (λ a → index a ≟ i) (NE.toList (Group.members g)))

    lines : (gs : List (Group source)) → AccountId → List (Line gs)
    lines [] i = []
    lines (g ∷ gs) i = hits g i ++ map suc (lines gs i)

    first : (gs : List (Group source)) → Line gs → AccountId
    first (g ∷ gs) zero = index (NE.head (Group.members g))
    first (g ∷ gs) (suc j) = first gs j

    listed : ∀ gs (j : Line gs) → j ∈ lines gs (first gs j)
    listed (g ∷ gs) zero with index a ≟ index a where a = NE.head (Group.members g)
    ... | yes _ = here refl
    ... | no diff = ⊥-elim (diff refl)
    listed (g ∷ gs) (suc j) = ∈-++⁺ʳ (hits g (first gs j)) (∈-map⁺ suc (listed gs j))

    partition? : ∀ gs → Dec (∀ i → ∃ λ j → lines gs i ≡ j ∷ [])
    partition? gs = all? (λ i → singleton? (lines gs i))

EachAccountOnce : ∀ {source} → List (Group source) → Set
EachAccountOnce gs = True (partition? gs)

record Report (source : Chart) : Set where
  constructor by
  field
    groups : List (Group source)
    {{unique}} : UniqueAccounts (headings groups)
    {{complete}} : EachAccountOnce groups

module View {source : Chart} (report : Report source) where
  open Report report

  target : Chart
  target = chart (headings groups) (Chart.units source) {{unique}} {{Chart.uniqueUnits source}}

  open Books target public

  private
    m = length (Chart.units source)
    n = length (Chart.accounts source)
    k = length (headings groups)
    module Source = Books source
    module A = Accounting m k
    module L = Bookkeeping m n
    module R = Bookkeeping m k
    open Reporting m
    assignment = toWitness {a? = partition? groups} complete

  bucket : Fin n → Fin k
  bucket i = proj₁ (assignment i)

  -- Member order does not affect the sums. The first member carries
  -- the balance if we choose to write closing entries.
  representative : Fin k → Fin n
  representative = first groups

  covers : bucket ∘ representative ≗ id
  covers j = only (proj₂ (assignment (representative j))) (listed groups j)

  module Projection = Along bucket
  module QuotientReport = Quotient bucket representative covers

  private
    relabel : Source.Posting → Posting
    relabel (Source.line p a x u) = line p (named (bucket (index a))) x u

    project-row : ∀ ps → collect bucket (Source.row ps) ≗ row (map relabel ps)
    project-row [] = collect-ε bucket
    project-row (Source.line p a x u ∷ ps) j = trans
      (collect-∙ bucket (A.δ (index a) t) (Source.row ps) j)
      (cong₂ A.P._∙ᵀ_ (collect-δ bucket (index a) t j) (project-row ps j))
      where t = A.P.embed p (oneUnit u x)

    entry : Source.Entry → Entry
    entry (Source.checked date memo ps ok) = checked date memo (map relabel ps)
      (A.balanced-cong (project-row ps) (Projection.balanced (Source.row ps) ok))

  -- Keep the register, including every line of a net-zero transfer.
  project : Source.Journal → Journal
  project = map entry

  project-close : ∀ js → collect bucket (L.entries (Source.close js)) ≗ R.entries (close (project js))
  project-close js = Projection.post-related (Source.close []) (close []) (collect-ε bucket) (steps js)
    where
    steps : ∀ es → Pointwise Projection.Related (map Source.asTx es) (map asTx (project es))
    steps [] = []
    steps (e ∷ es) = project-row (Source.Entry.postings e) ∷ steps es

  private
    module Internal = Reconciliation m bucket
    module Sweep = Internal.Using representative covers
    module G = AbelianGroup A.P.abelianGroup
    open Adjustments source bucket

  -- Both operations return additions to the original, detailed journal.
  closing : (date memo : String) → Source.Journal → Source.Journal
  closing date memo js = issue date memo (Sweep.closing (Source.close js))

  closed : ∀ date memo js i → L.entries (Source.close (js ++ closing date memo js)) i G.≈
    collect representative (R.entries (close (project js))) i
  closed date memo js i = G.trans
    (G.reflexive (issued date memo js (Sweep.closing (Source.close js)) i))
    (G.trans (Sweep.closed (Source.close js) i) (G.reflexive (collect-cong representative (project-close js) i)))

  unchanged : ∀ date memo js j → R.entries (close (project (js ++ closing date memo js))) j G.≈
    R.entries (close (project js)) j
  unchanged date memo js j = G.trans (G.reflexive (sym (project-close after j)))
    (G.trans (collect-net bucket (L.entries (Source.close after)) (collect representative before)
      (closed date memo js) j) (G.reflexive (QuotientReport.section before j)))
    where
    after = js ++ closing date memo js
    before = R.entries (close (project js))

  Agreement : Source.Journal → Source.Journal → Set
  Agreement js ks = Internal.SameReport (Source.close js) (Source.close ks)

  Outcome : Source.Journal → Source.Journal → Maybe Source.Journal → Set
  Outcome js ks nothing = ¬ Agreement js ks
  Outcome js ks (just additions) = Agreement js ks ×
    (∀ i → L.entries (Source.close (js ++ additions)) i G.≈ L.entries (Source.close ks) i)

  private
    decide : (date memo : String) → ∀ js ks → ∃ (Outcome js ks)
    decide date memo js ks = answer (Internal.sameReport? b c)
      where
      b = Source.close js
      c = Source.close ks
      ts = Sweep.plan b c
      answer : Dec (Agreement js ks) → ∃ (Outcome js ks)
      answer (no different) = nothing , different
      answer (yes same) = just (issue date memo ts) , same ,
        λ i → G.trans (G.reflexive (issued date memo js ts i)) (Sweep.sufficient b c same i)

  reconcile : (date memo : String) → Source.Journal → Source.Journal → Maybe Source.Journal
  reconcile date memo js ks = proj₁ (decide date memo js ks)

  reconciled : ∀ date memo js ks → Outcome js ks (reconcile date memo js ks)
  reconciled date memo js ks = proj₂ (decide date memo js ks)
