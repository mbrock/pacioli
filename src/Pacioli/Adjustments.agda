{-# OPTIONS --safe #-}

module Pacioli.Adjustments where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; length; map)
open import Data.List.Relation.Binary.Pointwise.Base using (Pointwise; []; _∷_)
open import Data.Nat.Base as ℕ using (ℕ)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (_×_; _,_; map₁; proj₁; proj₂)
open import Data.String.Base using (String)
import Data.Vec.Base as Vec
import Data.Vec.Properties as Vec
open import Function.Base using (id)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≗_; refl; sym; trans; cong; cong₂)

open import Pacioli.Accounting using (module Accounting)
open import Pacioli.Journal
open import Pacioli.Ledger using (module Bookkeeping)
open import Pacioli.Reconciliation using (module Reconciliation)
open import Pacioli.Reporting using (module Reporting)
open import Pacioli.Vectors using (module NonNegativeVectors)

-- A transfer carries a vector. The daybook needs a line for each nonzero
-- commodity, without splitting a single transfer across several entries.
private
  module N = NonNegativeVectors

  Parts : ℕ → Set
  Parts m = List (Fin m × ℕ)

  shift : ∀ {m} → Parts m → Parts (ℕ.suc m)
  shift = map (map₁ suc)

  parts : ∀ {m} → N.Amount m → Parts m
  parts Vec.[] = []
  parts (ℕ.zero Vec.∷ xs) = shift (parts xs)
  parts (q@(ℕ.suc _) Vec.∷ xs) = (zero , q) ∷ shift (parts xs)

  combine : ∀ {m} → Parts m → N.Amount m
  combine {m} [] = Vec.replicate m 0
  combine {m} ((i , q) ∷ ps) = N._+_ m (N.single m i q) (combine ps)

  combine-shift : ∀ {m} (ps : Parts m) → combine (shift ps) ≡ 0 Vec.∷ combine ps
  combine-shift [] = refl
  combine-shift ((i , q) ∷ ps) rewrite combine-shift ps = refl

  combine-parts : ∀ {m} (xs : N.Amount m) → combine (parts xs) ≡ xs
  combine-parts Vec.[] = refl
  combine-parts (ℕ.zero Vec.∷ xs) rewrite combine-shift (parts xs) | combine-parts xs = refl
  combine-parts (q@(ℕ.suc _) Vec.∷ xs) rewrite combine-shift (parts xs) | combine-parts xs =
    cong₂ Vec._∷_ (ℕ.+-identityʳ q) (Vec.zipWith-identityˡ ℕ.+-identityˡ xs)

module Adjustments (source : Chart) {k : ℕ} (q : Fin (length (Chart.accounts source)) → Fin k) where
  open Books source

  private
    m = length (Chart.units source)
    n = length (Chart.accounts source)
    module A = Accounting m n
    module L = Bookkeeping m n
    module F = Reconciliation m q
    open Reporting m
    open A using (δ)
    open A.P using (_∙ᵀ_; εᵀ; embed)

    lines : Orientation → Fin n → Parts m → List Posting → List Posting
    lines p a [] ps = ps
    lines p a ((u , x) ∷ us) ps = line p (named a) x (named u) ∷ lines p a us ps

    embed-ε : ∀ p → embed p (Vec.replicate m 0) ≡ εᵀ
    embed-ε DB = refl
    embed-ε CB = refl

    embed-+ : ∀ p x y → embed p (N._+_ m x y) ≡ embed p x ∙ᵀ embed p y
    embed-+ DB x y = cong (N._+_ m x y //_) (sym (L.M.identityˡ L.M.ε))
    embed-+ CB x y = cong (_// N._+_ m x y) (sym (L.M.identityˡ L.M.ε))

    lines-row : ∀ p a us ps i → δ a (embed p (combine us)) i ∙ᵀ row ps i ≡ row (lines p a us ps) i
    lines-row p a [] ps i rewrite embed-ε p | δ-ε a i = Gross.identityˡ _
    lines-row p a ((u , x) ∷ us) ps i
      rewrite embed-+ p (N.single m u x) (combine us)
            | δ-∙ a (embed p (N.single m u x)) (embed p (combine us)) i =
      trans (Gross.assoc _ _ _) (cong (δ a (embed p (N.single m u x)) i ∙ᵀ_) (lines-row p a us ps i))

    leg : ∀ p a x ps i → δ a (embed p x) i ∙ᵀ row ps i ≡ row (lines p a (parts x) ps) i
    leg p a x ps i = trans (cong (λ v → δ a (embed p v) i ∙ᵀ row ps i) (sym (combine-parts x)))
      (lines-row p a (parts x) ps i)

    postings : F.Transfer → List Posting
    postings (F.move x a b _) = lines DB a (parts x) (lines CB b (parts x) [])

    exact-row : ∀ t → proj₁ (F.asTx t) ≗ row (postings t)
    exact-row (F.move x a b _) i = trans
      (cong (δ a (embed DB x) i ∙ᵀ_) (trans (sym (Gross.identityʳ _)) (leg CB b x [] i)))
      (leg DB a x (lines CB b (parts x) []) i)

    dated : String → String → F.Transfer → Entry
    dated date memo t = checked date memo (postings t)
      (A.balanced-cong (exact-row t) (proj₂ (F.asTx t)))

  issue : String → String → List F.Transfer → Journal
  issue date memo = map (dated date memo)

  -- Appending the dated entries implements the plan, down to both gross columns.
  issued : ∀ date memo js ts → L.entries (close (js ++ issue date memo ts)) ≗
    L.entries (L.postJournal (close js) (F.journal ts))
  issued date memo js ts rewrite close-++ js (issue date memo ts) = λ i →
    trans (sym (Along.post-related id b b (collect-id (L.entries b)) (steps ts) i))
          (collect-id (L.entries (L.postJournal b (F.journal ts))) i)
    where
    b = close js
    steps : ∀ us → Pointwise (Along.Related id) (F.journal us) (map asTx (issue date memo us))
    steps [] = []
    steps (t ∷ us) = (λ i → trans (collect-id (proj₁ (F.asTx t)) i) (exact-row t i)) ∷ steps us
