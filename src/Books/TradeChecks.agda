{-# OPTIONS --safe #-}

module Books.TradeChecks where

open import Data.Bool.Base using (false; true)
open import Data.Empty using (⊥)
open import Data.Integer.Base using (ℤ; +_; -_; _<ᵇ_)
open import Data.List.Base using (List; tabulate)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; sym; cong)
open import Books.Trades
open import Pacioli.Adequacy using (module Futures)
import Pacioli.Ledger as Ledger

private module B = Ledger.Bookkeeping 2 2

holdings : balance (journal trades) "wallet" "ETH" ≡ + 1
holdings = refl

realized : report rates trades ≡ matched (lot "2025-03-15" 1500 ∷ []) (resolved (+ 1630000))
realized = refl

pending : report (λ _ → nothing) trades ≡ matched (lot "2025-03-15" 1500 ∷ []) (missing "2025-01-10")
pending = refl

second-sale : report rates sold-out ≡ matched [] (missing "2025-03-15")
second-sale = refl

-- The second sale loses 11,750 SEK. The first gain was 16,300 SEK.
net-gain : report with-march sold-out ≡ matched [] (resolved (+ 455000))
net-gain = refl

no-reuse : report rates (sold-out ++ sell "2025-06-13" 600 ∷ []) ≡ oversold "2025-06-13"
no-reuse = refl

split-sale : matches split ≡ matched (lot "2025-03-15" 1500 ∷ [])
  (fill 2 "2025-01-10" 1000 "2025-06-12" 1300 ∷
   fill 2 "2025-03-15" 1500 "2025-06-12" 1300 ∷ [])
split-sale = refl

-- Both fills share a disposal date. Request its quote only once.
needed : missingRates (λ _ → nothing) split ≡ matched (lot "2025-03-15" 1500 ∷ [])
  ("2025-01-10" ∷ "2025-06-12" ∷ "2025-03-15" ∷ [])
needed = refl

-- The first sale leaves March untouched in the one-unit example.
no-open-quote : missingRates rates trades ≡ matched (lot "2025-03-15" 1500 ∷ []) []
no-open-quote = refl

-- 4 × 1,300 × 11 − 2 × 1,000 × 11.20 − 2 × 1,500 × 11.50 = 300 SEK.
split-gain : report with-march split ≡ matched (lot "2025-03-15" 1500 ∷ []) (resolved (+ 30000))
split-gain = refl

split-cash : balance (journal split) "wallet" "EUR" ≡ - (+ 1300)
split-cash = refl

-- Both purchases clear before the sale pays us. The same movements
-- are decreases on the credit-balance counterparty's euro account.
fund-purchases : minimumOpening (journal split) "wallet" "EUR" ≡ 6500
fund-purchases = refl

fund-counterparty : minimumOpening (journal split) "exchange" "EUR" ≡ 6500
fund-counterparty = refl

no-opening-eth : minimumOpening (journal split) "wallet" "ETH" ≡ 0
no-opening-eth = refl

-- Posting order within one clearing event is not a payment schedule.
private
  netting : Entry
  netting = transaction "2025-06-13" "Net settlement" do
    cr "wallet"   11 "EUR"
    dr "wallet"    8 "EUR"
    dr "exchange"  3 "EUR"
    end

one-cut : minimumOpening (netting ∷ []) "wallet" "EUR" ≡ 3
one-cut = refl

short-by-one : report rates (split ++ (on "2025-06-13" sell 2 ETH at 600 EUR) ∷ [])
  ≡ oversold "2025-06-13"
short-by-one = refl

-- A later purchase cannot displace the remainder of the March lot.
private
  follow-up : List Trade
  follow-up = split ++ do
    on "2025-06-12" buy  2 ETH at 900 EUR
    on "2025-06-12" sell 1 ETH at 1500 EUR
    end

remainder-first : report with-march follow-up ≡
  matched (holding "2025-06-12" 2 900 ∷ []) (resolved (- (+ 45000)))
remainder-first = refl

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

-- Even storing today's exact answer alongside all gross totals cannot
-- make this a checkpoint from which to resume tomorrow's calculation.
private
  before : ℕ → ℕ → List Trade
  before x y = buy "2025-01-10" x ∷ buy "2025-03-15" y ∷ []

  gainToday : List Trade → Maybe (Result ℤ)
  gainToday h with report flat h
  ... | oversold _ = nothing
  ... | matched _ result = just result

  module Q = Futures gainToday
  SameRecord : List Trade → List Trade → Set
  SameRecord h k = (totals h ≡ totals k) × (gainToday h ≡ gainToday k)

  different-gains : + 1650000 ≡ + 1100000 → ⊥
  different-gains eq = impossible (cong (_<ᵇ + 1650000) eq)
    where
    impossible : false ≡ true → ⊥
    impossible ()

cannot-resume : Q.Stable SameRecord → ⊥
cannot-resume advance = different-gains (extract (sameFuture (sell "2025-06-12" 2500 ∷ [])))
  where
  sameFuture : Q.SameFuture (before 1000 1500) (before 1500 1000)
  sameFuture = Q.coarsest {R = SameRecord} proj₂ (λ {h k} → advance {h} {k})
    {before 1000 1500} {before 1500 1000} (refl , refl)
  extract : ∀ {x y : ℤ} → just (resolved x) ≡ just (resolved y) → x ≡ y
  extract refl = refl

no-fifo-from-totals : (read : List B.R.T → ℤ) →
  (∀ h lots amount → report flat h ≡ matched lots (resolved amount) → read (totals h) ≡ amount) → ⊥
no-fifo-from-totals read correct = different-gains different
  where
  different : + 1650000 ≡ + 1100000
  different = trans (sym (correct trades _ _ refl))
    (trans (cong read same-totals) (correct other _ _ refl))
