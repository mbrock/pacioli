{-# OPTIONS --safe #-}

module Books.Trades where

open import Data.Bool.Base using (false; true)
open import Data.Empty using (⊥)
open import Data.Integer.Base using (ℤ; +_; _<ᵇ_)
open import Data.List.Base using (List; map; tabulate)
open import Data.Maybe.Base using (just; nothing)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; sym; cong)
open import Pacioli.FIFO public
open import Pacioli.Journal public
import Pacioli.Ledger as Ledger

exchange : Chart
exchange = chart (account "wallet" DB ∷ account "exchange" CB ∷ [])
                 ("ETH" ∷ "EUR" ∷ [])
open Books exchange public
private module B = Ledger.Bookkeeping 2 2

-- Each leg balances in its own commodity. These are changes from zero,
-- not an assertion that we have cash available to fund the purchases.
recordTrade : Trade → Entry
recordTrade (buy date euros) = checked date "Buy ETH"
  (dr "wallet" 1 "ETH" ∷ cr "exchange" 1 "ETH" ∷
   dr "exchange" euros "EUR" ∷ cr "wallet" euros "EUR" ∷ [])
  (B.M.identityʳ _)
recordTrade (sell date euros) = checked date "Sell ETH"
  (dr "exchange" 1 "ETH" ∷ cr "wallet" 1 "ETH" ∷
   dr "wallet" euros "EUR" ∷ cr "exchange" euros "EUR" ∷ [])
  (B.M.identityʳ _)

journal : List Trade → Journal
journal = map recordTrade

trades : List Trade
trades = do
  buy  "2025-01-10" 1000
  buy  "2025-03-15" 1500
  sell "2025-06-12" 2500
  end

-- Hypothetical observations in öre per euro. No March quote required.
rates : Snapshot
rates "2025-01-10" = just (observation "example" "2025-01-11" 1120)
rates "2025-06-12" = just (observation "example" "2025-06-13" 1100)
rates _ = nothing

holdings : balance (journal trades) "wallet" "ETH" ≡ + 1
holdings = refl

realized : report rates trades ≡ matched (lot "2025-03-15" 1500 ∷ []) (resolved (+ 1630000))
realized = refl

pending : report (λ _ → nothing) trades ≡ matched (lot "2025-03-15" 1500 ∷ []) (missing "2025-01-10")
pending = refl

sold-out : List Trade
sold-out = trades ++ sell "2025-06-12" 500 ∷ []

second-sale : report rates sold-out ≡ matched [] (missing "2025-03-15")
second-sale = refl

with-march : Snapshot
with-march "2025-03-15" = just (observation "example" "2025-03-17" 1150)
with-march d = rates d

-- The second sale loses 11,750 SEK. The first gain was 16,300 SEK.
net-gain : report with-march sold-out ≡ matched [] (resolved (+ 455000))
net-gain = refl

no-reuse : report rates (sold-out ++ sell "2025-06-13" 600 ∷ []) ≡ oversold "2025-06-13"
no-reuse = refl

-- Can the aggregate ledger answer the FIFO question? Keep even the gross
-- totals, and give the proposed reader a known, constant exchange rate.
private
  flat : Snapshot
  flat _ = just (observation "fixed" "2025-06-13" 1100)

  other : List Trade
  other = do
    buy  "2025-01-10" 1500
    buy  "2025-03-15" 1000
    sell "2025-06-12" 2500
    end

totals : List Trade → List B.R.T
totals history = tabulate (B.entries (close (journal history)))

same-totals : totals trades ≡ totals other
same-totals = refl

no-fifo-from-totals : (read : List B.R.T → ℤ) →
  (∀ h lots amount → report flat h ≡ matched lots (resolved amount) → read (totals h) ≡ amount) → ⊥
no-fifo-from-totals read correct = impossible (cong (_<ᵇ + 1650000) different)
  where
  different : + 1650000 ≡ + 1100000
  different = trans (sym (correct trades _ _ refl))
    (trans (cong read same-totals) (correct other _ _ refl))
  impossible : false ≡ true → ⊥
  impossible ()
