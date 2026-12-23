{-# OPTIONS --safe #-}

module Books.Closing where

open import Pacioli.Reports
open import Books.YearEnd using (module Operating; module Sheet; trial; grouped)
open import Books.Statements using (january)
open import Data.Bool.Base using (false)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (proj₂)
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

-- Even with a hand-written close, the next journal is exactly the one we
-- would generate from January in isolation.
month : Journal
month = project january

fresh-start = Sheet.restart "2027-01-31" "January" (trial ++ compound) month (proj₂ accepted)
