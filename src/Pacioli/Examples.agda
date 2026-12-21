{-# OPTIONS --safe #-}

module Pacioli.Examples where

import Data.Nat.Base as ℕ
open import Data.Nat.Base using (ℕ)
open import Data.Vec.Base as Vec using ([]; _∷_)
open import Data.Fin.Base using (Fin; zero; suc)
import Data.Integer.Base as ℤ
import Data.List.Base as List
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Relation.Nullary.Decidable.Core using (does)
open import Data.Bool.Base using (false)

open import Pacioli.Core
open import Pacioli.Accounting
open import Pacioli.Ledger

module ExampleSystem where

  open Accounting 2 3

  usd eur : Amount
  usd = 1 ∷ 0 ∷ []
  eur = 0 ∷ 1 ∷ []

  cash revenue equity : Fin 3
  cash    = zero
  revenue = suc zero
  equity  = suc (suc zero)

  infixl 7 _*_
  _*_ : ℕ → Amount → Amount
  k * x = Vec.map (k ℕ.*_) x

  cashSale : Tx
  cashSale = swap (10 * usd) cash revenue

  open Bookkeeping 2 3

  side : Classification
  side zero = DB
  side (suc _) = CB

  book : Ledger
  book = postJournal (opening side (λ _ _ → ℤ.0ℤ) (λ _ → refl)) (cashSale List.∷ List.[])

  cash-increases : decode side (entries book) cash zero ≡ ℤ.+ 10
  cash-increases = refl

  revenue-increases : decode side (entries book) revenue zero ≡ ℤ.+ 10
  revenue-increases = refl

  revenue-on-left : decode (λ _ → DB) (entries book) revenue zero ≡ ℤ.-[1+ 9 ]
  revenue-on-left = refl

  -- Equal counts of different currencies do not cancel.
  mixed-currencies : does (trialBalance? (λ i →
    δ cash (P.embed DB usd) i P.∙ᵀ δ revenue (P.embed CB eur) i)) ≡ false
  mixed-currencies = refl
