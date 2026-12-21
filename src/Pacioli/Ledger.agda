{-# OPTIONS --safe #-}

module Pacioli.Ledger where

open import Algebra.Bundles using (AbelianGroup; CommutativeMonoid)
open import Data.Fin.Base as Fin using (zero)
import Data.Integer.Base as ℤ
import Data.Integer.Properties as ℤ
import Data.Integer.Tactic.RingSolver as Ring
open import Data.List.Base using (List; []; _∷_; foldl; map)
open import Data.Nat.Base using (ℕ; zero; suc)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Vec.Functional using (Vector; tail)
import Data.Vec.Properties as Vec
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Decidable.Core using (Dec; map′)

open import Pacioli.Core
open import Pacioli.Accounting
open import Pacioli.Vectors using (module VectorIntegerReading)

module Bookkeeping (m n : ℕ) where
  open Accounting m n
  module R = VectorIntegerReading m
  module M = CommutativeMonoid R.N.Amounts
  open import Algebra.Properties.Monoid.Sum (AbelianGroup.monoid P.abelianGroup) using (sum)

  -- The classification belongs to the equation, not to the stored entries.
  Classification Terms Entries : Set
  Classification = Vector Orientation n
  Terms = Vector R.IntVector n
  Entries = Vector R.T n

  encode : Classification → Terms → Entries
  encode side xs i = R.encodeVector (side i) (xs i)

  decode : Classification → Entries → Terms
  decode side row i = R.readVector (side i) (row i)

  decode-encode : ∀ side xs i j → decode side (encode side xs) i j ≡ xs i j
  decode-encode side xs i = R.read-encode (side i) (xs i)

  encode-decode : ∀ side row i → encode side (decode side row) i P.≈ᵀ row i
  encode-decode side row i = R.encode-read (side i) (row i)

  private
    includeOn : Orientation → Orientation → ℤ.ℤ → ℤ.ℤ
    includeOn DB DB x = x
    includeOn CB CB x = x
    includeOn _  _  x = ℤ.0ℤ

  subtotal : ∀ {k} → Orientation → Vector Orientation k → Vector R.IntVector k → R.IntVector
  subtotal {zero}  p side xs j = ℤ.0ℤ
  subtotal {suc k} p side xs j = includeOn p (side zero) (xs zero j) ℤ.+
    subtotal p (tail side) (tail xs) j

  Equation : Classification → Terms → Set
  Equation side xs = ∀ j → subtotal DB side xs j ≡ subtotal CB side xs j

  private
    debit-step : ∀ a l r → a ℤ.+ (l ℤ.- r) ≡ (a ℤ.+ l) ℤ.- (ℤ.0ℤ ℤ.+ r)
    debit-step = Ring.solve-∀

    credit-step : ∀ a l r → ℤ.- a ℤ.+ (l ℤ.- r) ≡ (ℤ.0ℤ ℤ.+ l) ℤ.- (a ℤ.+ r)
    credit-step = Ring.solve-∀

    -- Use one common reading for the total, but the assigned reading for
    -- each term. Moving a term across the equals sign reverses its reading.
    difference : ∀ {k} (side : Vector Orientation k) (xs : Vector R.IntVector k)
      (row : Vector R.T k) → (∀ i j → R.readVector (side i) (row i) j ≡ xs i j) →
      ∀ j → R.toℤᵛ (sum row) j ≡ subtotal DB side xs j ℤ.- subtotal CB side xs j
    difference {zero} side xs row reads j = R.toℤᵛ-ε j
    difference {suc k} side xs row reads j = trans (R.toℤᵛ-homo (row zero) (sum (tail row)) j)
      (trans (cong₂ ℤ._+_ headEq (difference (tail side) (tail xs) (tail row)
        (λ i → reads (Fin.suc i)) j)) (term (side zero) (xs zero j) _ _))
      where
      signed : Orientation → ℤ.ℤ → ℤ.ℤ
      signed DB a = a
      signed CB a = ℤ.- a
      undo : ∀ p x → R.toℤᵛ x j ≡ signed p (R.readVector p x j)
      undo DB x = refl
      undo CB x = R.toℤᵛ-inverse (x P.⁻¹ᵀ) j
      headEq = trans (undo (side zero) (row zero)) (cong (signed (side zero)) (reads zero j))
      term : ∀ p a l r → signed p a ℤ.+ (l ℤ.- r) ≡
        (includeOn DB p a ℤ.+ l) ℤ.- (includeOn CB p a ℤ.+ r)
      term DB = debit-step
      term CB = credit-step

  encode-balanced : ∀ side xs → Equation side xs → Balanced (encode side xs)
  encode-balanced side xs eq = R.toℤᵛ-injective (total (encode side xs)) P.εᵀ λ j →
    trans (difference side xs (encode side xs) (decode-encode side xs) j)
      (trans (ℤ.i≡j⇒i-j≡0 (eq j)) (sym (R.toℤᵛ-ε j)))

  balanced-equation : ∀ side xs row → (∀ i j → decode side row i j ≡ xs i j) →
    Balanced row → Equation side xs
  balanced-equation side xs row reads ok j = ℤ.i-j≡0⇒i≡j _ _
    (trans (sym (difference side xs row reads j))
      (trans (R.toℤᵛ-cong (total row) P.εᵀ ok j) (R.toℤᵛ-ε j)))

  balanced-encode : ∀ side xs → Balanced (encode side xs) → Equation side xs
  balanced-encode side xs = balanced-equation side xs (encode side xs) (decode-encode side xs)

  decode-balanced : ∀ side row → Balanced row → Equation side (decode side row)
  decode-balanced side row = balanced-equation side (decode side row) row (λ _ _ → refl)

  record Ledger : Set where
    constructor ledger
    field
      entries : Entries
      balanced : Balanced entries
  open Ledger public

  opening : ∀ side xs → Equation side xs → Ledger
  opening side xs eq = ledger (encode side xs) (encode-balanced side xs eq)

  Journal : Set
  Journal = List Tx

  postJournal : Ledger → Journal → Ledger
  postJournal book [] = book
  postJournal (ledger row ok) (tx ∷ rest) = postJournal (ledger (proj₁ next) (proj₂ next)) rest
    where next = post (row , ok) tx

  -- SSS adds the signed changes in a single account and commodity.
  -- A uniform DB classification gives the zero-sum convention.
  postSigned : Classification → Entries → Journal → Terms
  postSigned side row journal i j = foldl ℤ._+_ (decode side row i j)
    (map (λ tx → decode side (proj₁ tx) i j) journal)

  decode-postJournal : ∀ side book journal i j →
    decode side (entries (postJournal book journal)) i j ≡
    postSigned side (entries book) journal i j
  decode-postJournal side book [] i j = refl
  decode-postJournal side (ledger row ok) (tx ∷ rest) i j =
    trans (decode-postJournal side (ledger (proj₁ next) (proj₂ next)) rest i j)
      (cong (λ z → foldl ℤ._+_ z (map (λ t → decode side (proj₁ t) i j) rest))
        (R.ToℤᵛGroup.IsGroupIsomorphism.∙-homo (R.reading-iso (side i)) (row i) (proj₁ tx i) j))
    where next = post (row , ok) tx

  trialBalance : ∀ row → Balanced row → debit (total row) ≡ credit (total row)
  trialBalance row ok = trans (sym (M.identityʳ _)) (trans ok (M.identityˡ _))

  trialBalance? : (row : Entries) → Dec (Balanced row)
  trialBalance? row = map′ (λ eq → trans (M.identityʳ _) (trans eq (sym (M.identityˡ _))))
    (trialBalance row) (Vec.≡-dec ℕ._≟_ (debit (total row)) (credit (total row)))
