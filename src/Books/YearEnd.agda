{-# OPTIONS --safe #-}

module Books.YearEnd where

open import Pacioli.Reports
open import Data.Integer.Base using (+_)
open import Data.List.Base using (length; map)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans)

company : Chart
company = chart
  ( account "bank"       DB
  ∷ account "retained"   CB
  ∷ account "loan"       CB
  ∷ account "consulting" CB
  ∷ account "sales"      CB
  ∷ account "returns"    DB
  ∷ account "fees"       DB
  ∷ account "shipping"   DB
  ∷ [] ) ("EUR" ∷ [])

open Books company public

opening : Journal
opening = do
  transaction "2026-01-01" "Opening balances" do
    dr "bank"      100 "EUR"
    cr "retained"   60 "EUR"
    cr "loan"       40 "EUR"
    end
  end

operations : Journal
operations = do
  transaction "2026-01-12" "Consulting, net of fees" do
    dr "bank"        97 "EUR"
    dr "fees"         3 "EUR"
    cr "consulting" 100 "EUR"
    end
  transaction "2026-04-18" "Sale" do
    dr "bank"  25 "EUR"
    cr "sales" 25 "EUR"
    end
  transaction "2026-04-19" "Partial refund" do
    dr "returns" 5 "EUR"
    cr "bank"    5 "EUR"
    end
  transaction "2026-04-20" "Courier" do
    dr "shipping" 10 "EUR"
    cr "bank"     10 "EUR"
    end
  end

year : Journal
year = opening ++ operations

-- First group revenues and expenses separately. Returns reduce revenue.
operating : Report company
operating = by do
  group "bank"     DB [ "bank" ]
  group "retained" CB [ "retained" ]
  group "loan"     CB [ "loan" ]
  group "revenue"  CB ("consulting" ∷ "sales" ∷ "returns" ∷ [])
  group "expenses" DB ("fees" ∷ "shipping" ∷ [])
  end

module Operating = View operating

trial : Operating.Journal
trial = Operating.project year

-- The five-to-three quotient {1}, {2,4,5}, {3} in chapter V.
balanceSheet : Report Operating.target
balanceSheet = by do
  group "bank"   DB [ "bank" ]
  group "equity" CB ("retained" ∷ "revenue" ∷ "expenses" ∷ [])
  group "loan"   CB [ "loan" ]
  end

module Sheet = View balanceSheet

sheet : Sheet.Journal
sheet = Sheet.project trial

module Direct = View (operating then balanceSheet)

one-pass : map Sheet.Entry.postings sheet ≡ map Direct.Entry.postings (Direct.project year)
one-pass = refl

assets : Sheet.balance sheet "bank" "EUR" ≡ + 207
assets = refl

equity : Sheet.balance sheet "equity" "EUR" ≡ + 167
equity = refl

before-closing : Sheet.turnover sheet "equity" "EUR" ≡ 18 // 185
before-closing = refl

-- Now actually write the entries, either in the detail or on the five accounts.
private
  date memo : String
  date = "2026-12-31"
  memo = "Close to retained earnings"

detailed : Journal
detailed = Direct.closing date memo year

grouped : Operating.Journal
grouped = Sheet.closing date memo trial

five : length detailed ≡ 5
five = refl

two : length grouped ≡ 2
two = refl

-- All five operating balances agree, including the two cleared accounts.
after-either-close = InStages.closing operating balanceSheet date memo year

retained : balance (year ++ detailed) "retained" "EUR" ≡ + 167
retained = refl

same-retained : Operating.balance (trial ++ grouped) "retained" "EUR" ≡ + 167
same-retained = trans (sym (after-either-close "retained" "EUR")) retained

cleared : Direct.closing date "Close again" (year ++ detailed) ≡ []
cleared = refl

-- Grouping first let the €5 refund offset revenue before the sweep.
close-first : Direct.turnover (Direct.project (year ++ detailed)) "equity" "EUR" ≡ 161 // 328
close-first = refl

group-first : Sheet.turnover (Sheet.project (trial ++ grouped)) "equity" "EUR" ≡ 151 // 318
group-first = refl
