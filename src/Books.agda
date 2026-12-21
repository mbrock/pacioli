{-# OPTIONS --safe #-}

module Books where

open import Books.Chart
open import Books.January
open import Data.Integer.Base using (+_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

february : Journal
february = do
  transaction "2026-02-03" "ATM withdrawal" do
    dr "assets:cash" 40 "EUR"
    cr "assets:bank" 40 "EUR"
    end
  end

books : Journal
books = january ++ february

bank-statement : balance books "assets:bank" "EUR" ≡ + 557
bank-statement = refl

income : balance books "income:consulting" "EUR" ≡ + 100
income = refl

dollars : balance books "assets:cash" "USD" ≡ + 20
dollars = refl
