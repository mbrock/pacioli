{-# OPTIONS --safe #-}

module Pacioli.Examples where

import Data.Nat.Base as ℕ
open import Data.Nat.Base using (ℕ)
open import Data.Vec.Base as Vec using ([]; _∷_)
open import Data.Fin.Base using (Fin; zero; suc)

open import Pacioli.Accounting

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
