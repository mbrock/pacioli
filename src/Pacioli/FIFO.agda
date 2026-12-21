{-# OPTIONS --safe #-}

module Pacioli.FIFO where

open import Agda.Builtin.String using (primStringEquality)
open import Data.Integer.Base using (ℤ; _⊖_; _+_; +_)
open import Data.List.Base using (List; []; _∷_; _++_; reverse; concatMap; deduplicateᵇ; filterᵇ)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing; is-nothing)
open import Data.Nat.Base using (ℕ; zero; suc; NonZero; _*_; _∸_)
open import Data.Nat.Base public using (nonZero)
open import Data.Product.Base using (_×_; _,_)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; sym; cong₂)

-- One asset, priced per unit. The date selects a rate; journal order
-- determines priority, including for two acquisitions on the same date.
data Trade : Set where
  purchase disposal : (date : String) (units eurosEach : ℕ) .{{_ : NonZero units}} → Trade

pattern buy d p = purchase d 1 p
pattern sell d p = disposal d 1 p

record Lot : Set where
  constructor holding
  field
    date : String
    units : ℕ
    euros : ℕ

pattern lot d p = holding d 1 p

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
gain (holding acquired n cost) (holding disposed m proceeds) = do
  entry ← ask acquired pure
  exit ← ask disposed pure
  pure ((m * proceeds * Quote.örePerEuro exit) ⊖ (n * cost * Quote.örePerEuro entry))

-- Only the two selected dates matter, even for partial snapshots.
gain-agrees : ∀ {units} (r s : Snapshot) d e x y → r d ≡ s d → r e ≡ s e →
  run r (gain (holding d units x) (holding e units y)) ≡
  run s (gain (holding d units x) (holding e units y))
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

-- Each match has one quantity shared by both legs, even when a single
-- disposal spans several acquisitions. Prices are euros per unit.
record Match : Set where
  constructor fill
  field
    quantity : ℕ
    acquired : String
    cost : ℕ
    disposed : String
    proceeds : ℕ

matches : List Trade → Inventory (List Match)
matches = go [] []
  where
  -- Consume whole lots, never one recursive step per unit. Keep any
  -- unspent part at the front with its original date and price.
  take : String → ℕ → ℕ → List Lot → List Match → Inventory (List Match)
  take d p zero lots acc = matched lots acc
  take d p (suc n) [] acc = oversold d
  take d p (suc n) (holding a q c ∷ lots) acc with q ∸ suc n
  ... | zero = take d p (suc n ∸ q) lots (fill q a c d p ∷ acc)
  ... | suc left = matched (holding a (suc left) c ∷ lots) (fill (suc n) a c d p ∷ acc)

  go : List Lot → List Match → List Trade → Inventory (List Match)
  go lots acc [] = matched lots (reverse acc)
  go lots acc (purchase d n p ∷ rest) = go (lots ++ holding d n p ∷ []) acc rest
  go lots acc (disposal d n p ∷ rest) with take d p n lots acc
  ... | oversold date = oversold date
  ... | matched left fills = go left fills rest

-- Unlike an arbitrary Reading, a FIFO report's dependencies are known
-- before the first answer arrives. Keep dates in first-use order.
missingRates : Snapshot → List Trade → Inventory (List String)
missingRates rates trades with matches trades
... | oversold d = oversold d
... | matched lots fills = matched lots
  (filterᵇ (λ d → is-nothing (rates d)) (deduplicateᵇ primStringEquality (concatMap dates fills)))
  where
  dates : Match → List String
  dates (fill _ a _ d _) = a ∷ d ∷ []

realize : Match → Reading ℤ
realize (fill n a c d p) = gain (holding a n c) (holding d n p)

totalGain : List Match → Reading ℤ
totalGain [] = pure (+ 0)
totalGain (x ∷ xs) = do
  change ← realize x
  rest ← totalGain xs
  pure (change + rest)

fifo : List Trade → Inventory (Reading ℤ)
fifo trades with matches trades
... | oversold date = oversold date
... | matched lots fills = matched lots (totalGain fills)

report : Snapshot → List Trade → Inventory (Result ℤ)
report rates trades with fifo trades
... | oversold d = oversold d
... | matched lots total = matched lots (run rates total)

private
  continue : ∀ {A B : Set} → Result A → (A → Result B) → Result B
  continue (missing d) k = missing d
  continue (resolved x) k = k x

  run-bind : ∀ {A B} rates (r : Reading A) (k : A → Reading B) →
    run rates (r >>= k) ≡ continue (run rates r) (λ x → run rates (k x))
  run-bind rates (pure x) k = refl
  run-bind rates (ask d next) k with rates d
  ... | nothing = refl
  ... | just q = run-bind rates (next q) k

  combine : Result ℤ → Result ℤ → Result ℤ
  combine x y = continue x λ a → continue y λ b → resolved (a + b)

  run-step : ∀ r x xs → run r (totalGain (x ∷ xs)) ≡
    combine (run r (realize x)) (run r (totalGain xs))
  run-step r x xs = trans (run-bind r (realize x) (λ a → totalGain xs >>= λ b → pure (a + b))) step
    where
    step : continue (run r (realize x)) (λ a → run r (totalGain xs >>= λ b → pure (a + b))) ≡
      combine (run r (realize x)) (run r (totalGain xs))
    step with run r (realize x)
    ... | missing d = refl
    ... | resolved a = run-bind r (totalGain xs) (λ b → pure (a + b))

-- Open lots impose no requirements on the snapshot.
total-agrees : ∀ (r s : Snapshot) xs →
  All (λ x → (r (Match.acquired x) ≡ s (Match.acquired x)) ×
             (r (Match.disposed x) ≡ s (Match.disposed x))) xs →
  run r (totalGain xs) ≡ run s (totalGain xs)
total-agrees r s [] [] = refl
total-agrees r s (x@(fill n a c d p) ∷ xs) ((first , second) ∷ rest) =
  trans (run-step r x xs) (trans
    (cong₂ combine (gain-agrees {n} r s a d c p first second) (total-agrees r s xs rest))
    (sym (run-step s x xs)))
