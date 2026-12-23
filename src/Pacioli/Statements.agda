{-# OPTIONS --safe #-}

module Pacioli.Statements where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Integer.Base using (ℤ; _+_)
import Data.Integer.Show as Int
open import Data.List.Base using (List; length; map; lookup; filter; allFin)
open import Data.List.NonEmpty.Base using (List⁺)
open import Data.String.Base using (String; padLeft; padRight) renaming (_++_ to _<>_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≗_; trans)

open import Pacioli.Financial using (module Financial)
open import Pacioli.Ledger using (module Bookkeeping)
open import Pacioli.Reporting using (module Reporting)
open import Pacioli.Reports public

open Financial public using (Role; BalanceSheet; IncomeStatement; Statements; Linked;
  position; income; statements; reconstruct)
open Financial.Roles public using (asset; liability; capital; revenue; expense)
open Name using (index)

record Item (source : Chart) : Set where
  constructor item
  field
    role : Role
    title : String
    members : List⁺ (Books.AccountName source)

  asGroup : Group source
  asGroup = group title (Financial.Roles.normal role) members

-- The usual partition check applies to the named lines. A role can have
-- several lines, or none at all: e.g. a company without a liability account.
record Layout (source : Chart) : Set where
  constructor classify
  field
    items : List (Item source)
    {{unique}} : UniqueAccounts (headings (map Item.asGroup items))
    {{complete}} : EachAccountOnce (map Item.asGroup items)

  report : Report source
  report = by (map Item.asGroup items) {{unique}} {{complete}}

  role : Fin (length (Report.destinations report)) → Role
  role = at items
    where
    at : ∀ xs → Fin (length (headings (map (Item.asGroup {source}) xs))) → Role
    at (x ∷ xs) zero = Item.role x
    at (x ∷ xs) (suc i) = at xs i

  private
    m = length (Chart.units source)
    module Lines = View report

  five : Lines.Journal → Bookkeeping.Ledger m 5
  five js = Reporting.Along.ledger m role (Lines.close js)

-- For the summary alone, the earlier journal can be replaced by its
-- balance sheet in each commodity. The detailed lines still need the books.
record Snapshot {source : Chart} (layout : Layout source) : Set where
  constructor snapshot
  field
    sheet : Books.Commodity source → BalanceSheet
    balanced : ∀ u → Financial.Balances (sheet u)

module _ {source : Chart} {layout : Layout source} (saved : Snapshot layout)
  (during : Books.Journal source) where
  private
    module F = Financial.Totals (length (Chart.units source))
    change = Layout.five layout (View.project (Layout.report layout) during)

  carry : Books.Commodity source → Statements
  carry u = F.carry (Snapshot.sheet saved u) change (index u)

  carry-linked : ∀ u → Linked (carry u)
  carry-linked u = F.carry-linked (Snapshot.sheet saved u) (Snapshot.balanced saved u) change (index u)

-- The journal boundary selects the period. The label only names it.
module ForPeriod {source : Chart} (layout : Layout source) (label : String)
  (before during : Books.Journal source) where
  module Lines = View (Layout.report layout)

  broughtForward movements toDate : Lines.Journal
  broughtForward = Lines.project before
  movements = Lines.project during
  toDate = broughtForward ++ movements

  private
    open Layout layout using (role; five)
    open Chart Lines.target using (accounts; units)
    open Books source using (Commodity)
    m = length units
    module F = Financial.Totals m
    module B = Bookkeeping m 5
    module L = Bookkeeping m (length accounts)
    open Reporting m

    start = five broughtForward
    change = five movements
    finish = five toDate
    added : ∀ i → B.entries finish i ≡ B.entries start i Gross.∙ B.entries change i
    added i = trans (collect-cong role (Lines.close-sum broughtForward movements) i)
      (collect-∙ role (L.entries (Lines.close broughtForward)) (L.entries (Lines.close movements)) i)

  figures : Commodity → Statements
  figures u = F.period start change finish (index u)

  linked : ∀ u → Linked (figures u)
  linked u = F.linked start change finish added (index u)

  openingSheet closingSheet : Snapshot layout
  openingSheet = snapshot (λ u → Statements.opening (figures u)) (λ u → Linked.opening-balances (linked u))
  closingSheet = snapshot (λ u → Statements.closing (figures u)) (λ u → Linked.closing-balances (linked u))

  carried : ∀ u → figures u ≡ carry openingSheet during u
  carried u = F.carried start change finish added (index u)

  net : Commodity → Role → ℤ
  net u r = B.decode Financial.Roles.normal (B.entries change) r (index u)

  recovered : ∀ u → let open Statements (figures u) in reconstruct opening activity closing ≗ net u
  recovered u = F.recovered start change finish added (index u)

  private
    details : Role → (String → Lines.AccountName → String) → List String
    details r draw = map (λ i → draw ("  " <> Account.name (lookup accounts i)) (named i))
      (filter (λ i → role i ≟ r) (allFin (length accounts)))

    column : String → String
    column text = " " <> padLeft ' ' 10 text

    amount : String → ℤ → String
    amount title x = padRight ' ' 35 title <> column (Int.show x)

    pair : String → ℤ → ℤ → String
    pair title x y = padRight ' ' 24 title <> column (Int.show x) <> column (Int.show y)

  module _ (u : Commodity) where
    private
      open Statements (figures u)
      open BalanceSheet
      open IncomeStatement using (expenses; profit)

      heading : String → String
      heading title = title <> "  " <> label <> "  " <> lookup units (index u)

      flow stock : String → Lines.AccountName → String
      flow title a = amount title (Lines.balance movements a u)
      stock title a = pair title (Lines.balance broughtForward a u) (Lines.balance toDate a u)

      unclosed : Lines.Journal → ℤ
      unclosed js = profit (F.performance (five js) (index u))

    incomeStatement : List String
    incomeStatement = heading "Income statement" ∷
      details revenue flow ++
      amount "Net revenue" (IncomeStatement.revenue activity) ∷
      details expense flow ++
      amount "Total expenses" (expenses activity) ∷
      amount "Profit (loss)" (profit activity) ∷ []

    changesInEquity : List String
    changesInEquity = heading "Changes in equity" ∷
      amount "Opening equity" (equity opening) ∷
      amount "Direct equity changes" directEquity ∷
      amount "Profit (loss)" (profit activity) ∷
      amount "Closing equity" (equity closing) ∷ []

    balanceSheet : List String
    balanceSheet = heading "Balance sheet" ∷
      (padRight ' ' 24 "" <> column "Opening" <> column "Closing") ∷
      details asset stock ++
      pair "Total assets" (assets opening) (assets closing) ∷
      details liability stock ++
      pair "Total liabilities" (liabilities opening) (liabilities closing) ∷
      details capital stock ++
      pair "  Unclosed earnings" (unclosed broughtForward) (unclosed toDate) ∷
      pair "Total equity" (equity opening) (equity closing) ∷
      pair "Liabilities and equity" (liabilities opening + equity opening) (liabilities closing + equity closing) ∷ []

    report : List String
    report = incomeStatement ++ "" ∷ changesInEquity ++ "" ∷ balanceSheet
