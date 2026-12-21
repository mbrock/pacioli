{-# OPTIONS --safe #-}

module Books.January where

open import Books.Chart

january : Journal
january = do
  transaction "2026-01-01" "Opening balances" do
    dr "assets:bank"    500 "EUR"
    dr "assets:cash"     20 "USD"
    cr "equity:opening" 500 "EUR"
    cr "equity:opening"  20 "USD"
    end

  transaction "2026-01-12" "Consulting invoice, net of fees" do
    dr "assets:bank"        97 "EUR"
    dr "expenses:fees"       3 "EUR"
    cr "income:consulting" 100 "EUR"
    end
  end
