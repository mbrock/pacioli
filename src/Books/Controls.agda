{-# OPTIONS --safe #-}

module Books.Controls where

open import Pacioli.Recovery
open import Books.YearEnd using (module Operating; balanceSheet; trial)
open import Books.Closing using (income; december; summary; position-matches)
open import Data.Bool.Base using (false)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F)
open import Data.Integer.Base using (+_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.String.Base using (String)
import Data.Vec.Functional as V
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym)
open import Relation.Nullary.Decidable.Core public using (does)

-- All three lines differ from the income statement. It still balances.
module Income = View income

draft : Income.Journal
draft = do
  Income.transaction "2026" "Income statement" do
    Income.dr "profit"   117 "EUR"
    Income.dr "expenses"   8 "EUR"
    Income.cr "revenue"  125 "EUR"
    end
  end

crossed straight split : Report Operating.target
crossed = by do
  group "bank + expenses" DB ("bank" ∷ "expenses" ∷ [])
  group "loan + revenue"  CB ("loan" ∷ "revenue" ∷ [])
  group "retained"        CB [ "retained" ]
  end
straight = by do
  group "bank - revenue"  DB ("bank" ∷ "revenue" ∷ [])
  group "loan - expenses" CB ("loan" ∷ "expenses" ∷ [])
  group "retained"        CB [ "retained" ]
  end
split = by do
  group "bank - revenue" DB ("bank" ∷ "revenue" ∷ [])
  group "loan"           CB [ "loan" ]
  group "retained"       CB [ "retained" ]
  group "expenses"       DB [ "expenses" ]
  end

module Cross = View crossed
module Split = View split

totals : Cross.Journal
totals = do
  Cross.transaction "2026" "Cross-check" do
    Cross.dr "bank + expenses" 220 "EUR"
    Cross.cr "loan + revenue"  160 "EUR"
    Cross.cr "retained"         60 "EUR"
    end
  end

detail : Split.Journal
detail = do
  Split.transaction "2026" "Split check" do
    Split.dr "bank - revenue" 87 "EUR"
    Split.cr "loan"           40 "EUR"
    Split.cr "retained"       60 "EUR"
    Split.dr "expenses"       13 "EUR"
    end
  end

module Alarm = Detect balanceSheet income crossed {{tt}}
three = Alarm.file december draft totals

disagree : does (Alarm.consistent? three) ≡ false
disagree = refl

-- Three incompatible explanations of the same three documents.
drop-position : Alarm.assuming three 0F "bank" "EUR" ≡ + 212
drop-position = refl

drop-income : Alarm.assuming three 1F "bank" "EUR" ≡ + 207
drop-income = refl

drop-control : Alarm.assuming three 2F "retained" "EUR" ≡ + 50
drop-control = refl

-- Even two different minimal checks leave a hole between them.
module Six = Folder (balanceSheet V.∷ income V.∷ crossed V.∷ straight V.∷ V.[])

still-blind : does Six.Code.anyTwo? ≡ false
still-blind = refl

module Desk = Correct balanceSheet income crossed split {{tt}}
four = Desk.file december draft totals detail
module Mail = Desk.From four {{tt}}

which : String
which = label Mail.discrepancy
  where
  label : Maybe (Fin 4) → String
  label nothing   = "All four agree"
  label (just 0F) = "Balance sheet"
  label (just 1F) = "Income statement"
  label (just 2F) = "Cross-check"
  label (just 3F) = "Split check"

located : Mail.discrepancy ≡ just 1F
located = refl

capital : Mail.restore "retained" "EUR" ≡ + 60
capital = refl

module Fix = Mail.Sheet 1F "profit"
adjustment = Fix.adjustment "2026-12-31" "Correct the income statement"

profit : Income.balance (draft ++ adjustment) "profit" "EUR" ≡ + 107
profit = refl

-- Only now open the original journal. Verify the premise on the other
-- three sheets, then recover every account and every income line.
survivors : Desk.Agrees 1F trial four
survivors 0F _ a u = sym (position-matches a u)
survivors 1F ne = ⊥-elim (ne refl)
survivors 2F _ (named 0F) (named 0F) = refl
survivors 2F _ (named 1F) (named 0F) = refl
survivors 2F _ (named 2F) (named 0F) = refl
survivors 3F _ (named 0F) (named 0F) = refl
survivors 3F _ (named 1F) (named 0F) = refl
survivors 3F _ (named 2F) (named 0F) = refl
survivors 3F _ (named 3F) (named 0F) = refl

all-five = Mail.recovers 1F trial survivors
all-three = Fix.repaired 1F trial survivors "2026-12-31" "Correct the income statement"

module Clean = Desk.From (Desk.file december summary totals detail) {{tt}}

clean : Clean.discrepancy ≡ nothing
clean = refl

-- The statements describe the company; both checks describe empty books.
mixed = Desk.file december summary [] []

refuse : does (Desk.recover? mixed) ≡ false
refuse = refl

-- A second error can also frame an innocent sheet. Change the split
-- check to agree with the other company that could have sent the draft.
altered : Split.Journal
altered = detail ++ do
  Split.transaction "2026" "Amend check" do
    Split.dr "loan"     5 "EUR"
    Split.cr "expenses" 5 "EUR"
    end
  end

module Framed = Desk.From (Desk.file december draft totals altered) {{tt}}

accused : Framed.discrepancy ≡ just 0F
accused = refl

wrong-bank : Framed.restore "bank" "EUR" ≡ + 212
wrong-bank = refl
