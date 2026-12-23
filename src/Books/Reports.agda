{-# OPTIONS --safe #-}

module Books.Reports where

open import Books using (books; february)
open import Books.Chart as Detail using (studio)
open import Books.January using (january)
open import Pacioli.Reports
open import Data.Integer.Base using (+_)
open import Data.List.Base using (map)
open import Data.Maybe.Base as Maybe using (Maybe; just; nothing)
open import Data.Product.Base using (proj₁)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl)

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

-- Can we get from the January balances to today's by internal entries alone?
adjustment : Maybe Detail.Journal
adjustment = Activity.reconcile "2026-02-28" "Reconcile cash" january books

matches : Maybe.map (map Detail.Entry.postings) adjustment ≡ just (map Detail.Entry.postings february)
matches = refl

same-report : Activity.Agreement january books
same-report = proj₁ (Activity.reconciled "2026-02-28" "Reconcile cash" january books)

bank-changed : Detail.balance january "assets:bank" "EUR" ≢ Detail.balance books "assets:bank" "EUR"
bank-changed ()

already-agree : Activity.reconcile "2026-02-28" "Reconcile cash" books books ≡ just []
already-agree = refl

-- Internal entries cannot supply the missing opening balances and sale.
different : Activity.reconcile "2026-02-28" "Reconcile cash" [] books ≡ nothing
different = refl
