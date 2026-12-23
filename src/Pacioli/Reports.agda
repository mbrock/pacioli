{-# OPTIONS --safe #-}

module Pacioli.Reports where

open import Algebra.Bundles using (AbelianGroup)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_; all?)
open import Data.Integer.Base using (ℤ; _+_; _-_)
open import Data.Integer.Properties using (+-0-abelianGroup; +-identityʳ)
open import Data.List.Base using (List; length; map; filter)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-++⁺ʳ)
open import Data.List.NonEmpty.Base as NE public using (_∷_; [_])
open import Data.List.Properties using (map-∘; map-++)
open import Data.List.Relation.Binary.Pointwise.Base using (Pointwise; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
import Data.Nat.Base as ℕ
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String)
open import Function.Base using (id; _∘_)
open import Function.Bundles using (_⇔_; mk⇔; Equivalence)
open import Function.Construct.Composition using (_⇔-∘_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≗_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Decidable as Dec using (Dec; yes; no; True; toWitness; _×?_)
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

headings : ∀ {source} → List (Group source) → List Account
headings = map λ g → account (Group.title g) (Group.normal g)

private
  singleton? : ∀ {A : Set} (xs : List A) → Dec (∃ λ x → xs ≡ x ∷ [])
  singleton? [] = no λ { (_ , ()) }
  singleton? (x ∷ []) = yes (x , refl)
  singleton? (_ ∷ _ ∷ _) = no λ { (_ , ()) }

  -- Read the first hit directly. Extracting it from the partition proof
  -- would recheck the whole chart at each edge of each reconstruction.
  single : ∀ {A : Set} (xs : List A) → (∃ λ x → xs ≡ x ∷ []) → A
  single [] (_ , ())
  single (x ∷ _) _ = x

  only : ∀ {A : Set} {xs : List A} {y} (one : ∃ λ x → xs ≡ x ∷ []) → y ∈ xs → single xs one ≡ y
  only (_ , refl) (here eq) = sym eq
  only (_ , refl) (there ())

  module _ {source : Chart} where
    AccountId = Fin (length (Chart.accounts source))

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

-- Keep the two maps, so a report on a report needs no second declaration
-- of the original accounts. Only the forward map is used to read the books.
record Report (source : Chart) : Set where
  constructor quotient
  field
    destinations : List Account
    {{unique}} : UniqueAccounts destinations
    bucket : Fin (length (Chart.accounts source)) → Fin (length destinations)
    representative : Fin (length destinations) → Fin (length (Chart.accounts source))
    covers : bucket ∘ representative ≗ id

  target : Chart
  target = chart destinations (Chart.units source) {{unique}} {{Chart.uniqueUnits source}}

-- Member order does not affect the sums. The first member carries
-- the balance if we choose to write closing entries.
by : ∀ {source} (groups : List (Group source)) →
  {{unique : UniqueAccounts (headings groups)}} → {{complete : EachAccountOnce groups}} → Report source
by gs {{unique}} {{complete}} = quotient (headings gs) {{unique}} (λ i → single (lines gs i) (assignment i)) (first gs)
  (λ j → only (assignment (first gs j)) (listed gs j))
  where assignment = toWitness {a? = partition? gs} complete

infixl 5 _then_
_then_ : ∀ {source} (p : Report source) → Report (Report.target p) → Report source
p then q = quotient Q.destinations {{Q.unique}} (Q.bucket ∘ P.bucket)
  (P.representative ∘ Q.representative)
  (λ j → trans (cong Q.bucket (P.covers (Q.representative j))) (Q.covers j))
  where module P = Report p; module Q = Report q

-- The same change of names works in both directions: group by line,
-- or put each line on its chosen representative.
module Rename (source : Chart) (destinations : List Account) {{unique : UniqueAccounts destinations}}
  (bucket : Fin (length (Chart.accounts source)) → Fin (length destinations)) where
  open Books (chart destinations (Chart.units source) {{unique}} {{Chart.uniqueUnits source}})

  private
    m = length (Chart.units source)
    n = length (Chart.accounts source)
    k = length destinations
    module Source = Books source
    module A = Accounting m k
    module L = Bookkeeping m n
    module R = Bookkeeping m k
    open Reporting m
    module Projection = Along bucket

  relabel : Source.Posting → Posting
  relabel (Source.line p a x u) = line p (named (bucket (index a))) x u

  private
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

  projected-sum : ∀ js ks a u → balance (project (js ++ ks)) a u ≡
    balance (project js) a u + balance (project ks) a u
  projected-sum js ks a u = trans (cong (λ es → balance es a u) (map-++ entry js ks))
    (balance-sum (project js) (project ks) a u)

  project-close : ∀ js → collect bucket (L.entries (Source.close js)) ≗ R.entries (close (project js))
  project-close js = Projection.post-related (Source.close []) (close []) (collect-ε bucket) (steps js)
    where
    steps : ∀ es → Pointwise Projection.Related (map Source.asTx es) (map asTx (project es))
    steps [] = []
    steps (e ∷ es) = project-row (Source.Entry.postings e) ∷ steps es

module View {source : Chart} (report : Report source) where
  open Report report public using (target; bucket; representative; covers)
  open Books target public
  open Rename source (Report.destinations report) {{Report.unique report}} bucket public
  open Rename target (Chart.accounts source) {{Chart.uniqueAccounts source}} representative public
    using () renaming (project to lift; project-close to lift-close)

  private
    m = length (Chart.units source)
    module Source = Books source
    module L = Bookkeeping m (length (Chart.accounts source))
    module R = Bookkeeping m (length (Chart.accounts target))
    open Reporting m
    module Internal = Reconciliation m bucket
    module Sweep = Internal.Using representative covers
    module G = AbelianGroup L.R.P.abelianGroup
    open import Algebra.Properties.AbelianGroup L.R.P.abelianGroup using (∙-cancelˡ; inverseˡ-unique; inverseʳ-unique)
    open import Algebra.Properties.AbelianGroup +-0-abelianGroup using (x≈z//y; identityʳ-unique)
      renaming (∙-cancelʳ to +-cancelʳ)
    open Adjustments source bucket

  module Projection = Along bucket
  module QuotientReport = Quotient bucket representative covers

  project-lift : ∀ js → SameBalances (project (lift js)) js
  project-lift js = Equivalence.to (same-balances (project (lift js)) js) λ j → G.reflexive
    (trans (sym (project-close (lift js) j))
      (trans (collect-cong bucket (λ i → sym (lift-close js i)) j) (QuotientReport.section (R.entries (close js)) j)))

  -- Closing and reconciliation return additions to the original, detailed journal.
  closing : (date memo : String) → Source.Journal → Source.Journal
  closing date memo js = issue date memo (Sweep.closing (Source.close js))

  closing-cong : ∀ date memo js ks → Sweep.SameTemporary (Source.close js) (Source.close ks) →
    closing date memo js ≡ closing date memo ks
  closing-cong date memo js ks same = cong (issue date memo)
    (Sweep.closing-cong (Source.close js) (Source.close ks) same)

  closed : ∀ date memo js i → L.entries (Source.close (js ++ closing date memo js)) i G.≈
    collect representative (R.entries (close (project js))) i
  closed date memo js i = G.trans
    (G.reflexive (issued date memo js (Sweep.closing (Source.close js)) i))
    (G.trans (Sweep.closed (Source.close js) i) (G.reflexive (collect-cong representative (project-close js) i)))

  Agreement : Source.Journal → Source.Journal → Set
  Agreement js ks = SameBalances (project js) (project ks)

  agreement : ∀ js ks → Internal.SameReport (Source.close js) (Source.close ks) ⇔ Agreement js ks
  agreement js ks = same-balances (project js) (project ks) ⇔-∘ mk⇔
    (λ eq j → G.trans (G.sym (left j)) (G.trans (eq j) (right j)))
    (λ eq j → G.trans (left j) (G.trans (eq j) (G.sym (right j))))
    where
    left  = λ j → G.reflexive (project-close js j)
    right = λ j → G.reflexive (project-close ks j)

  -- A common continuation can neither create nor hide a discrepancy.
  agreement-after : ∀ js ks later → Agreement js ks ⇔ Agreement (js ++ later) (ks ++ later)
  agreement-after js ks later = mk⇔
    (λ same a u → trans (projected-sum js later a u)
      (trans (cong (_+ balance (project later) a u) (same a u)) (sym (projected-sum ks later a u))))
    (λ same a u → +-cancelʳ (balance (project later) a u) _ _
      (trans (sym (projected-sum js later a u)) (trans (same a u) (projected-sum ks later a u))))

  preserves : ∀ js cs → Agreement (js ++ cs) js ⇔ Agreement cs []
  preserves js cs = mk⇔
    (λ same a u → trans (identityʳ-unique _ _ (trans (sym (projected-sum js cs a u)) (same a u)))
      (sym (balance-empty a u)))
    (λ silent a u → trans (projected-sum js cs a u)
      (trans (cong (balance (project js) a u +_) (trans (silent a u) (balance-empty a u))) (+-identityʳ _)))

  unchanged : ∀ date memo js → Agreement (js ++ closing date memo js) js
  unchanged date memo js = Equivalence.to (same-balances (project after) (project js)) λ j →
    G.trans (G.reflexive (sym (project-close after j)))
      (G.trans (collect-net bucket (L.entries (Source.close after)) (collect representative before)
        (closed date memo js) j) (G.reflexive (QuotientReport.section before j)))
    where
    after = js ++ closing date memo js
    before = R.entries (close (project js))

  Cleared : Source.Journal → Set
  Cleared js = Sweep.Cleared (Source.close js)

  cleared : ∀ date memo js → Cleared (js ++ closing date memo js)
  cleared date memo js i temp = G.trans (closed date memo js i)
    (G.reflexive (Sweep.off (R.entries (close (project js))) i temp))

  IsClose : Source.Journal → Source.Journal → Set
  IsClose js cs = Agreement (js ++ cs) js × Cleared (js ++ cs)

  isClose? : ∀ js cs → Dec (IsClose js cs)
  isClose? js cs = Dec.map (agreement (js ++ cs) js) (Internal.sameReport? after (Source.close js))
    ×? Sweep.cleared? after
    where after = Source.close (js ++ cs)

  normal-form : ∀ js cs → IsClose js cs → ∀ i → L.entries (Source.close (js ++ cs)) i G.≈
    collect representative (collect bucket (L.entries (Source.close js))) i
  normal-form js cs (same , clear) i = G.trans (Equivalence.to (Sweep.fixed after) clear i)
    (collect-net representative (collect bucket (L.entries after)) (collect bucket (L.entries (Source.close js)))
      (Equivalence.from (agreement (js ++ cs) js) same) i)
    where after = Source.close (js ++ cs)

  -- These two requirements fix the net effect of any closing procedure.
  unique-close : ∀ js cs ds → IsClose js cs → IsClose js ds → Source.SameBalances cs ds
  unique-close js cs ds c d = Equivalence.to (Source.same-balances cs ds) λ i →
    ∙-cancelˡ (L.entries (Source.close js) i) _ _
      (G.trans (G.sym (G.reflexive (Source.close-sum js cs i)))
        (G.trans (same i) (G.reflexive (Source.close-sum js ds i))))
    where same = λ i → G.trans (normal-form js cs c i) (G.sym (normal-form js ds d i))

  -- Given only the reported balances and the closing entries, read the
  -- old balances on the source chart. The snapshot can be a single entry.
  reopen : Journal → Source.Journal → Source.AccountName → Source.Commodity → ℤ
  reopen snapshot cs a u = Source.balance (lift snapshot) a u - Source.balance cs a u

  reopened : ∀ js snapshot cs → SameBalances snapshot (project js) → IsClose js cs →
    ∀ a u → reopen snapshot cs a u ≡ Source.balance js a u
  reopened js snapshot cs matches valid a u = sym (x≈z//y _ _ _
    (trans (sym (Source.balance-sum js cs a u)) (after a u)))
    where
    same = Equivalence.from (same-balances snapshot (project js)) matches
    after : Source.SameBalances (js ++ cs) (lift snapshot)
    after = Equivalence.to (Source.same-balances (js ++ cs) (lift snapshot)) λ i →
      G.trans (normal-form js cs valid i) (G.trans
        (collect-net representative (collect bucket (L.entries (Source.close js))) (R.entries (close snapshot))
          (λ j → G.trans (G.reflexive (project-close js j)) (G.sym (same j))) i)
        (G.reflexive (lift-close snapshot i)))

  -- The next sweep ignores the entire cleared past, even at list equality.
  restart : ∀ date memo before during → Cleared before →
    closing date memo (before ++ during) ≡ closing date memo during
  restart date memo before during zeroed = closing-cong date memo (before ++ during) during λ i temp →
    G.trans (G.reflexive (Source.close-sum before during i))
      (G.trans (G.∙-congʳ (zeroed i temp)) (G.identityˡ _))

  reclose : ∀ date memo js → Cleared js → closing date memo js ≡ []
  reclose date memo js zeroed = cong (issue date memo) (Sweep.nothing-to-close (Source.close js) zeroed)

  -- Close the entries alone instead. They report zero, so clearing them
  -- must give a full reversal, even when both closes were written by hand.
  isolated : ∀ js cs ds → IsClose js cs → IsClose cs ds → Source.SameBalances (cs ++ ds) []
  isolated js cs ds (first , _) (second , clear) = Equivalence.to (Source.same-balances (cs ++ ds) [])
    (Sweep.determines (Source.close (cs ++ ds)) (Source.close [])
      (Equivalence.from (agreement (cs ++ ds) []) (λ a u → trans (second a u) (silent a u))) clear)
    where silent = Equivalence.to (preserves js cs) first

  -- Two resets restore the initial temporary balances: both js and ds
  -- cancel cs there. The next generated list is literally the first one.
  alternates : ∀ date memo js cs ds → Cleared (js ++ cs) → Cleared (cs ++ ds) →
    closing date memo ds ≡ closing date memo js
  alternates date memo js cs ds first second = closing-cong date memo ds js λ i temp →
    G.trans (inverseʳ-unique _ _ (G.trans (G.sym (G.reflexive (Source.close-sum cs ds i))) (second i temp)))
      (G.sym (inverseˡ-unique _ _ (G.trans (G.sym (G.reflexive (Source.close-sum js cs i))) (first i temp))))

  Outcome : Source.Journal → Source.Journal → Maybe Source.Journal → Set
  Outcome js ks nothing = ¬ Agreement js ks
  Outcome js ks (just additions) = Agreement js ks × Source.SameBalances (js ++ additions) ks

  private
    decide : (date memo : String) → ∀ js ks → ∃ (Outcome js ks)
    decide date memo js ks = answer (Internal.sameReport? b c)
      where
      b = Source.close js
      c = Source.close ks
      ts = Sweep.plan b c
      additions = issue date memo ts
      answer : Dec (Internal.SameReport b c) → ∃ (Outcome js ks)
      answer (no different) = nothing , different ∘ Equivalence.from (agreement js ks)
      answer (yes same) = just additions , Equivalence.to (agreement js ks) same ,
        Equivalence.to (Source.same-balances (js ++ additions) ks)
          (λ i → G.trans (G.reflexive (issued date memo js ts i)) (Sweep.sufficient b c same i))

  reconcile : (date memo : String) → Source.Journal → Source.Journal → Maybe Source.Journal
  reconcile date memo js ks = proj₁ (decide date memo js ks)

  reconciled : ∀ date memo js ks → Outcome js ks (reconcile date memo js ks)
  reconciled date memo js ks = proj₂ (decide date memo js ks)

module InStages {source : Chart} (p : Report source) (q : Report (Report.target p)) where
  private
    module Source = Books source
    module P = View p
    module Q = View q
    module Direct = View (p then q)
    m = length (Chart.units source)
    module L = Bookkeeping m (length (Chart.accounts source))
    module M = Bookkeeping m (length (Chart.accounts P.target))
    module R = Bookkeeping m (length (Chart.accounts Q.target))
    module G = AbelianGroup M.R.P.abelianGroup
    open Reporting m

  -- Reporting in stages agrees line for line, before we even post the journal.
  postings : ∀ js → map Q.Entry.postings (Direct.project js) ≡
    map Q.Entry.postings (Q.project (P.project js))
  postings [] = refl
  postings (Source.checked _ _ ps _ ∷ js) =
    cong₂ _∷_ (map-∘ {g = Q.relabel} {f = P.relabel} ps) (postings js)

  totals : ∀ js → R.entries (Direct.close (Direct.project js)) ≗
    R.entries (Q.close (Q.project (P.project js)))
  totals js j = trans (sym (Direct.project-close js j))
    (trans (sym (collect-∘ P.bucket Q.bucket (L.entries (Source.close js)) j))
      (trans (collect-cong Q.bucket (P.project-close js) j) (Q.project-close (P.project js) j)))

  -- Closing before or after the first projection agrees on every intermediate
  -- balance. The two sets of closing entries need not have the same turnover.
  closing : ∀ date memo js → P.SameBalances (P.project (js ++ Direct.closing date memo js))
    (P.project js ++ Q.closing date memo (P.project js))
  closing date memo js = Equivalence.to (P.same-balances (P.project after) grouped) λ i →
    G.trans (G.reflexive (sym (P.project-close after i)))
      (G.trans (collect-net P.bucket (L.entries (Source.close after)) (collect Direct.representative final)
        (Direct.closed date memo js) i)
        (G.trans (G.reflexive (lift i)) (G.sym (Q.closed date memo (P.project js) i))))
    where
    after = js ++ Direct.closing date memo js
    grouped = P.project js ++ Q.closing date memo (P.project js)
    final = R.entries (Direct.close (Direct.project js))
    lift : collect P.bucket (collect Direct.representative final) ≗
      collect Q.representative (R.entries (Q.close (Q.project (P.project js))))
    lift j = trans (collect-∘ Direct.representative P.bucket final j)
      (trans (collect-map (λ a → P.covers (Q.representative a)) final j)
        (collect-cong Q.representative (totals js) j))
