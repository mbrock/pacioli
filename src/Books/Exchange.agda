{-# OPTIONS --safe #-}

module Books.Exchange where

open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.List.Base using (List; map)
open import Data.Nat.Base using (ℕ; _*_; _/_; _%_; suc)
import Data.Nat.Show as Nat
open import Data.String.Base using (String; padLeft) renaming (_++_ to _<>_)
open import Pacioli.FIFO public
open import Pacioli.Journal public
import Pacioli.Ledger as Ledger

pattern buyETH d n p = purchase d n p
pattern sellETH d n p = disposal d n p
syntax buyETH d n p = on d buy n ETH at p EUR
syntax sellETH d n p = on d sell n ETH at p EUR

exchange : Chart
exchange = chart (account "wallet" DB ∷ account "exchange" CB ∷ [])
                 ("ETH" ∷ "EUR" ∷ [])
open Books exchange public
private module B = Ledger.Bookkeeping 2 2

-- One entry per trade, even when FIFO splits it across several lots.
recordTrade : Trade → Entry
recordTrade (purchase date n price) = checked date ("Buy ETH at €" <> Nat.show price)
  (dr "wallet" n "ETH" ∷ cr "exchange" n "ETH" ∷
   dr "exchange" euros "EUR" ∷ cr "wallet" euros "EUR" ∷ [])
  (B.M.identityʳ _)
  where euros = n * price
recordTrade (disposal date n price) = checked date ("Sell ETH at €" <> Nat.show price)
  (dr "exchange" n "ETH" ∷ cr "wallet" n "ETH" ∷
   dr "wallet" euros "EUR" ∷ cr "exchange" euros "EUR" ∷ [])
  (B.M.identityʳ _)
  where euros = n * price

journal : List Trade → Journal
journal = map recordTrade

private
  kronor : ℕ → String
  kronor n = Nat.show (n / 100) <> "." <> padLeft '0' 2 (Nat.show (n % 100)) <> " SEK"

  amount : Result ℤ → String
  amount (missing d) = "missing EUR/SEK for " <> d
  amount (resolved (+ n)) = kronor n
  amount (resolved -[1+ n ]) = "-" <> kronor (suc n)

  basis : Lot → String
  basis (holding d n p) = Nat.show n <> " ETH bought " <> d <> " at €" <> Nat.show p <> " each"

-- Value each match separately so a missing rate doesn't hide other gains.
statement : Snapshot → List Trade → List String
statement rates history with matches history
... | oversold d = ("Insufficient ETH on " <> d) ∷ []
... | matched lots fills = map lineItem fills ++ map (λ l → "Open: " <> basis l) lots ++
  ("Net realized gain: " <> amount (run rates (totalGain fills))) ∷ []
  where
  lineItem : Match → String
  lineItem x@(fill n a c d p) = d <> "  Sold " <> basis (holding a n c) <>
    " for €" <> Nat.show (n * p) <> "; gain: " <> amount (run rates (realize x))
