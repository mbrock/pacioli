{-# OPTIONS --safe #-}

module Books.Closing where

open import Pacioli.ClosingEntries
open import Books.YearEnd using (module Operating; module Sheet; balanceSheet; opening; trial; grouped)
open import Books.Statements using (january)
open import Data.Bool.Base using (false)
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Integer.Base using (+_; -_)
open import Data.Product.Base using (proj₂)
open import Function.Bundles using (Equivalence)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Relation.Nullary.Decidable.Core using (does; toWitness)

open Operating

-- Move the right amount of profit. Is the year closed?
profit-only : Journal
profit-only = do
  transaction "2026-12-31" "Transfer profit" do
    dr "revenue"  107 "EUR"
    cr "retained" 107 "EUR"
    end
  end

right-retained : balance (trial ++ profit-only) "retained" "EUR" ≡ + 167
right-retained = refl

still-open : does (Sheet.isClose? trial profit-only) ≡ false
still-open = refl

-- Clear revenue and expenses in one compound entry instead of two transfers.
compound : Journal
compound = do
  transaction "2026-12-31" "Close the year" do
    dr "revenue"  120 "EUR"
    cr "expenses"  13 "EUR"
    cr "retained" 107 "EUR"
    end
  end

accepted : Sheet.IsClose trial compound
accepted = toWitness {a? = Sheet.isClose? trial compound} tt

same-effect : SameBalances compound grouped
same-effect = Sheet.unique-close trial compound grouped accepted
  (toWitness {a? = Sheet.isClose? trial grouped} tt)

one-entry : turnover compound "retained" "EUR" ≡ 0 // 107
one-entry = refl

two-transfers : turnover grouped "retained" "EUR" ≡ 13 // 120
two-transfers = refl

-- Closing the full books again gives no entries. Closing just the
-- compound entry reverses it, then a third sweep gives the usual pair.
opposite : Journal
opposite = Sheet.closing "2027-01-01" "Reverse the close" compound

undo = Sheet.isolated trial compound opposite accepted
  (toWitness {a? = Sheet.isClose? compound opposite} tt)

again : Sheet.closing "2026-12-31" "Close to retained earnings" opposite ≡ grouped
again = Sheet.alternates "2026-12-31" "Close to retained earnings" trial compound opposite
  (proj₂ accepted) (Sheet.cleared "2027-01-01" "Reverse the close" compound)

-- The companion of the balance sheet, checked against its choice of carriers.
income : Report Operating.target
income = by do
  group "profit"   DB ("retained" ∷ "bank" ∷ "loan" ∷ [])
  group "revenue"  CB [ "revenue" ]
  group "expenses" DB [ "expenses" ]
  end

module Pair = Paired balanceSheet income {{tt}}
open Pair

-- Read the compound entry alone.
profit : fromClose compound "profit" "EUR" ≡ + 107
profit = refl

-- Or start with just the three figures and regenerate both transfers.
summary : Income.Journal
summary = do
  Income.transaction "2026" "Income statement" do
    Income.dr "profit"   107 "EUR"
    Income.dr "expenses"  13 "EUR"
    Income.cr "revenue"  120 "EUR"
    end
  end

matches : Income.SameBalances summary (Income.project trial)
matches (named 0F) (named 0F) = refl
matches (named 1F) (named 0F) = refl
matches (named 2F) (named 0F) = refl

recovered = proj₂ (Equivalence.to (audit trial summary matches compound) accepted)

regenerated : fromIncome "2026-12-31" "Close to retained earnings" summary ≡ grouped
regenerated = from-income "2026-12-31" "Close to retained earnings" trial summary matches

-- Adding the opening balances a second time doesn't affect the income
-- lines at all. The audit still refuses the change in position.
doubled : does (audit? summary (compound ++ project opening)) ≡ false
doubled = refl

-- Keep one balance sheet entry and the hand-written close. We can still
-- read all five balances as they stood just before the close.
december : Sheet.Journal
december = do
  Sheet.transaction "2026-12-31" "Balance sheet" do
    Sheet.dr "bank"   207 "EUR"
    Sheet.cr "loan"    40 "EUR"
    Sheet.cr "equity" 167 "EUR"
    end
  end

position-matches : Sheet.SameBalances december (Sheet.project trial)
position-matches (named 0F) (named 0F) = refl
position-matches (named 1F) (named 0F) = refl
position-matches (named 2F) (named 0F) = refl

before-close = Sheet.reopened trial december compound position-matches accepted

-- January's balance sheet remembers December. Its close starts afresh.
month : Journal
month = project january

january-close : Journal → Journal
january-close = Sheet.closing "2027-01-31" "January"

fresh-start = proj₂ (Equivalence.to (boundary "2027-01-31" "January" trial compound month) accepted)

loss : fromClose (january-close month) "profit" "EUR" ≡ - (+ 5)
loss = refl

-- The bad December entry survives even a second check of profit alone.
after-error : Journal
after-error = january-close ((trial ++ profit-only) ++ month)

same-loss : fromClose after-error "profit" "EUR" ≡ - (+ 5)
same-loss = refl

stale-revenue : fromClose after-error "revenue" "EUR" ≡ + 13
stale-revenue = refl

-- A mathematical experiment on a copy of the books. Preserve income
-- instead of position, clearing the bank and loan into retained earnings.
module Other = Paired income balanceSheet {{tt}}

mirror : Journal
mirror = Income.closing "2026-12-31" "Keep income" trial

equity : Other.fromClose mirror "equity" "EUR" ≡ + 167
equity = refl

all-zero = reversal {{tt}} trial compound mirror accepted (toWitness {a? = Income.isClose? trial mirror} tt)

-- Lifting the two projected journals instead of posting the closing
-- entries gives back the original columns plus the trial totals at K.
lifted : Journal
lifted = Sheet.lift (Sheet.project trial) ++ Income.lift (Income.project trial)

extra-copy : turnover lifted "retained" "EUR" ≡ 240 // 300
extra-copy = refl

-- Same income figures, different carrier of profit. Now the reverse
-- operation leaves €107 in the bank after the two closes.
viaBank : Report Operating.target
viaBank = by do
  group "profit"   DB ("bank" ∷ "retained" ∷ "loan" ∷ [])
  group "revenue"  CB [ "revenue" ]
  group "expenses" DB [ "expenses" ]
  end

module OneWay = Paired balanceSheet viaBank {{tt}}

remainder : Journal
remainder = (trial ++ compound) ++ OneWay.Income.closing "2026-12-31" "Keep income" trial

stranded : balance remainder "bank" "EUR" ≡ + 107
stranded = refl
