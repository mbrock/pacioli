{-# OPTIONS --safe #-}

module Books.Statements where

open import Pacioli.Statements
open import Books.YearEnd using (company; opening; operations; year; detailed)
open import Data.Integer.Base using (ℤ; +_; -_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≗_; refl; sym; trans)

open Books company

layout : Layout company
layout = classify do
  item asset     "Bank"              [ "bank" ]
  item liability "Loan"              [ "loan" ]
  item capital   "Retained earnings" [ "retained" ]
  item revenue   "Consulting"        [ "consulting" ]
  item revenue   "Sales"             [ "sales" ]
  item revenue   "Sales returns"     [ "returns" ]
  item expense   "Fees"              [ "fees" ]
  item expense   "Shipping"          [ "shipping" ]
  end

module Annual = ForPeriod layout "2026" opening operations

annual : Annual.figures "EUR" ≡ statements
  (position (+ 100) (+ 40) (+ 60)) (income (+ 120) (+ 13) (+ 107)) (+ 0)
  (position (+ 207) (+ 40) (+ 167))
annual = refl

refund : Annual.Lines.balance Annual.movements "Sales returns" "EUR" ≡ - (+ 5)
refund = refl

-- Read the five closing entries as a period of their own.
module Close = ForPeriod layout "Closing entries" year detailed

offset : Close.figures "EUR" ≡ statements
  (position (+ 207) (+ 40) (+ 167)) (income (- (+ 120)) (- (+ 13)) (- (+ 107))) (+ 107)
  (position (+ 207) (+ 40) (+ 167))
offset = refl

-- In January cash rises by €33, equity falls by €17, and the loss is €5.
january : Journal
january = do
  transaction "2027-01-04" "Draw on the loan" do
    dr "bank" 50 "EUR"
    cr "loan" 50 "EUR"
    end
  transaction "2027-01-08" "Dividend" do
    dr "retained" 12 "EUR"
    cr "bank"     12 "EUR"
    end
  transaction "2027-01-11" "Courier" do
    dr "shipping" 5 "EUR"
    cr "bank"     5 "EUR"
    end
  end

module January = ForPeriod layout "January 2027" (year ++ detailed) january
module WithoutClose = ForPeriod layout "January 2027" year january

loss : January.figures "EUR" ≡ statements
  (position (+ 207) (+ 40) (+ 167)) (income (+ 0) (+ 5) (- (+ 5))) (- (+ 12))
  (position (+ 240) (+ 90) (+ 150))
loss = refl

-- Forward: keep just December's balance sheet and the new journal.
from-december : carry Annual.closingSheet january "EUR" ≡ January.figures "EUR"
from-december = sym (January.carried "EUR")

-- The retained and unclosed lines differ. All the summary figures agree.
same-month : WithoutClose.figures "EUR" ≡ January.figures "EUR"
same-month = trans (WithoutClose.carried "EUR") from-december

-- Backward: now put the journal aside. The two balance sheets and the
-- income statement suffice even for January's direct change in equity.
january-movements : Role → ℤ
january-movements = reconstruct (Snapshot.sheet Annual.closingSheet "EUR")
  (Statements.activity (January.figures "EUR")) (Snapshot.sheet January.closingSheet "EUR")

all-five : january-movements ≗ January.net "EUR"
all-five = January.recovered "EUR"
