{-# OPTIONS --safe #-}

module Books.Reports where

open import Books using (books; february)
open import Books.Chart using (studio)
open import Pacioli.Reports
open import Data.Integer.Base using (+_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

activity : Report studio
activity = by do
  group "assets"   DB ("assets:bank" ∷ "assets:cash" ∷ [])
  group "opening"  CB [ "equity:opening" ]
  group "earnings" CB ("income:consulting" ∷ "expenses:fees" ∷ [])
  end

module Activity = View activity

period : Activity.Journal
period = Activity.project books

liquid : Activity.balance period "assets" "EUR" ≡ + 597
liquid = refl

dollars : Activity.balance period "assets" "USD" ≡ + 20
dollars = refl

-- The fee is a debit even though earnings has a credit reading.
net : Activity.balance period "earnings" "EUR" ≡ + 97
net = refl

fee : Activity.turnover period "earnings" "EUR" ≡ 3 // 100
fee = refl

-- Both sides of the withdrawal reach the same line of the report.
withdrawal : Activity.turnover (Activity.project february) "assets" "EUR" ≡ 40 // 40
withdrawal = refl

gross : Activity.turnover period "assets" "EUR" ≡ 637 // 40
gross = refl
