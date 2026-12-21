{-# OPTIONS --safe #-}

module Books.Trades where

open import Books.Exchange public
open import Data.List.Base using (List)
open import Data.Maybe.Base using (just; nothing)

trades : List Trade
trades = do
  on "2025-01-10" buy  1 ETH at 1000 EUR
  on "2025-03-15" buy  1 ETH at 1500 EUR
  on "2025-06-12" sell 1 ETH at 2500 EUR
  end

sold-out : List Trade
sold-out = trades ++ do
  on "2025-06-12" sell 1 ETH at 500 EUR
  end

-- A separate book. The sale takes all of January and part of March.
split : List Trade
split = do
  on "2025-01-10" buy  2 ETH at 1000 EUR
  on "2025-03-15" buy  3 ETH at 1500 EUR
  on "2025-06-12" sell 4 ETH at 1300 EUR
  end

-- Hypothetical observations in öre per euro, keyed by effective date.
rates : Snapshot
rates "2025-01-10" = just (observation "example" "2025-01-11" 1120)
rates "2025-06-12" = just (observation "example" "2025-06-13" 1100)
rates _ = nothing

with-march : Snapshot
with-march "2025-03-15" = just (observation "example" "2025-03-17" 1150)
with-march d = rates d
