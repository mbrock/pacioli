{-# OPTIONS --safe #-}

module Books.Chart where

open import Pacioli.Journal public

studio : Chart
studio = chart
  ( account "assets:bank"       DB
  ∷ account "assets:cash"       DB
  ∷ account "equity:opening"    CB
  ∷ account "income:consulting" CB
  ∷ account "expenses:fees"     DB
  ∷ [] )
  ("EUR" ∷ "USD" ∷ [])

open Books studio public
