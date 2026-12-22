{-# OPTIONS --safe #-}

module Pacioli.Adequacy where

open import Data.List.Base using (List; []; _++_)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; cong; sym; trans)
open import Level using (0ℓ)

module Continuations (Event : Set) where
  History = List Event

  Stable : Rel History 0ℓ → Set
  Stable R = ∀ {h k} → R h k → ∀ suffix → R (h ++ suffix) (k ++ suffix)

-- A report partitions histories by the answer it gives today. Which
-- identifications can a running implementation safely keep tomorrow?
module Futures {Event Answer : Set} (ask : List Event → Answer) where
  open Continuations Event public

  Answers : Rel History 0ℓ → Set
  Answers R = ∀ {h k} → R h k → ask h ≡ ask k

  SameFuture : Rel History 0ℓ
  SameFuture h k = ∀ suffix → ask (h ++ suffix) ≡ ask (k ++ suffix)

  answers : Answers SameFuture
  answers {h} {k} same = trans (cong ask (sym (++-identityʳ h)))
    (trans (same []) (cong ask (++-identityʳ k)))

  stable : Stable SameFuture
  stable {h} {k} same first rest = trans (cong ask (++-assoc h first rest))
    (trans (same (first ++ rest)) (cong ask (sym (++-assoc k first rest))))

  coarsest : ∀ {R} → Answers R → Stable R → ∀ {h k} → R h k → SameFuture h k
  coarsest reads advance related suffix = reads (advance related suffix)
