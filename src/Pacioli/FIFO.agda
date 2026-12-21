{-# OPTIONS --safe #-}

module Pacioli.FIFO where

open import Data.Integer.Base using (ℤ; _⊖_; _+_; +_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; _*_)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

-- One asset, one unit per trade. The date selects a rate; journal order
-- determines priority, including for two acquisitions on the same date.
data Trade : Set where
  buy sell : (date : String) (euros : ℕ) → Trade

record Lot : Set where
  constructor lot
  field
    date : String
    euros : ℕ

-- A snapshot chooses at most one observation per effective date.
record Quote : Set where
  constructor observation
  field
    source observedAt : String
    örePerEuro : ℕ

Snapshot : Set
Snapshot = String → Maybe Quote

-- A free computation with one request. No lookup occurs while building it.
data Reading (A : Set) : Set where
  pure : A → Reading A
  ask : String → (Quote → Reading A) → Reading A

_>>=_ : ∀ {A B} → Reading A → (A → Reading B) → Reading B
pure x >>= f = f x
ask date next >>= f = ask date (λ q → next q >>= f)

data Result (A : Set) : Set where
  missing : String → Result A
  resolved : A → Result A

run : ∀ {A} → Snapshot → Reading A → Result A
run rates (pure x) = resolved x
run rates (ask date next) with rates date
... | nothing = missing date
... | just q = run rates (next q)

gain : Lot → Lot → Reading ℤ
gain (lot acquired cost) (lot disposed proceeds) = do
  entry ← ask acquired pure
  exit ← ask disposed pure
  pure ((proceeds * Quote.örePerEuro exit) ⊖ (cost * Quote.örePerEuro entry))

-- Only the two selected dates matter, even for partial snapshots.
gain-agrees : ∀ (r s : Snapshot) d e x y → r d ≡ s d → r e ≡ s e →
  run r (gain (lot d x) (lot e y)) ≡ run s (gain (lot d x) (lot e y))
gain-agrees r s d e x y first second with r d | s d | first
... | nothing | .nothing | refl = refl
... | just q | .(just q) | refl with r e | s e | second
...   | nothing | .nothing | refl = refl
...   | just p | .(just p) | refl = refl

-- Match the entire history before requesting evidence. An unmatched sale
-- is an inventory error even if an earlier sale still needs a quote.
data Inventory (A : Set) : Set where
  oversold : String → Inventory A
  matched : List Lot → A → Inventory A

fifo : List Trade → Inventory (Reading ℤ)
fifo = go [] (pure (+ 0))
  where
  go : List Lot → Reading ℤ → List Trade → Inventory (Reading ℤ)
  go lots total [] = matched lots total
  go lots total (buy d x ∷ rest) = go (lots ++ lot d x ∷ []) total rest
  go [] total (sell d x ∷ rest) = oversold d
  go (oldest ∷ lots) total (sell d x ∷ rest) = go lots updated rest
    where
    updated = do
      previous ← total
      change ← gain oldest (lot d x)
      pure (previous + change)

report : Snapshot → List Trade → Inventory (Result ℤ)
report rates trades with fifo trades
... | oversold d = oversold d
... | matched lots total = matched lots (run rates total)
