{-# OPTIONS --safe #-}

module Pacioli.Transfers where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (∃; _×_; _,_; proj₂)
open import Data.Vec.Base using (Vec; replicate; []; _∷_)
open import Function.Base using (id)
open import Function.Bundles using (_⇔_; mk⇔; Equivalence)
open import Function.Construct.Composition using (_⇔-∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans)
open import Relation.Nullary.Decidable.Core using (yes; no; decidable-stable)
open import Relation.Nullary.Negation.Core using (¬_)
open import Pacioli.Accounting using (module Accounting)
open import Pacioli.Core using (_//_; DB; CB)
open import Pacioli.Distinctions
open import Pacioli.Reporting using (module Reporting)

module Transfers where
  module _ {m n : ℕ} where
    open Accounting m n using (module P; swapRow)
    open Reporting m using (δ-ε; δ-here; δ-away)

    -- The total is always zero. Does any individual bucket move, net?
    Visible : Vec ℕ m → Fin n → Fin n → Set
    Visible x i j = ∃ λ k → ¬ (swapRow x i j k P.≈ᵀ P.εᵀ)

    zero-row : ∀ i j k → swapRow (replicate m 0) i j k P.≈ᵀ P.εᵀ
    zero-row i j k rewrite δ-ε i k | δ-ε j k = P.∙ᵀ-identityʳ P.εᵀ

    internal : ∀ x i k → swapRow x i i k P.≈ᵀ P.εᵀ
    internal x i k with i ≟ k
    ... | yes refl rewrite δ-here i (P.embed DB x) | δ-here i (P.embed CB x) =
      P.∙ᵀ-inverseʳ (P.embed DB x)
    ... | no diff rewrite δ-away i k (P.embed DB x) diff | δ-away i k (P.embed CB x) diff =
      P.∙ᵀ-identityʳ P.εᵀ

    -- At distinct endpoints the debit bucket alone detects the amount.
    external : ∀ x i j → i ≢ j → swapRow x i j i P.≈ᵀ P.εᵀ → x ≡ replicate m 0
    external x i j diff rewrite δ-here i (P.embed DB x) | δ-away j i (P.embed CB x) (λ e → diff (sym e)) =
      let d = P.embed DB x in λ eq → P.∙-cancelʳ (replicate m 0) x _
        (P.≈ᵀ-trans {d} {d P.∙ᵀ P.εᵀ} {P.εᵀ} (sym (P.∙ᵀ-identityʳ d)) eq)

    transfer : ∀ x i j → Visible x i j ⇔ (x ≢ replicate m 0 × i ≢ j)
    transfer x i j = mk⇔
      (λ { (k , moved) → (λ { refl → moved (zero-row i j k) }) , (λ { refl → moved (internal x i k) }) })
      (λ { (nonzero , diff) → i , λ eq → nonzero (external x i j diff eq) })

  -- p is the proposed grouping of names, q the grouping we must still
  -- be able to report. Their bucket labels need not be related.
  module Compare {A : Set} {n k : ℕ} (p : A → Fin n) (q : A → Fin k) where
    Refines : Set
    Refines = ∀ a b → p a ≡ p b → q a ≡ q b

    KeepsTransfers : ∀ {m} → Vec ℕ m → Set
    KeepsTransfers x = ∀ a b → Visible x (q a) (q b) → Visible x (p a) (p b)

    -- One fixed nonzero amount, tested between all names, suffices.
    refinement : ∀ {m} (x : Vec ℕ m) → x ≢ replicate m 0 → Refines ⇔ KeepsTransfers x
    refinement x nz = mk⇔
      (λ fine a b seen → Equivalence.from (transfer x (p a) (p b))
        (nz , λ eq → proj₂ (Equivalence.to (transfer x (q a) (q b)) seen) (fine a b eq)))
      (λ keep a b eq → decidable-stable (q a ≟ q b) λ diff →
        proj₂ (Equivalence.to (transfer x (p a) (p b))
          (keep a b (Equivalence.from (transfer x (q a) (q b)) (nz , diff)))) eq)

    module Membership = Questions (λ a i → q a ≡ i) (λ a i → q a ≟ i)
    module Report = Membership.Audit p

    audit : Refines ⇔ Report.Discrete
    audit = Report.implication ⇔-∘ mk⇔
      (λ fine a b eq i → mk⇔ (trans (sym (fine a b eq))) (trans (fine a b eq)))
      (λ good a b eq → Equivalence.from (good a b eq (q b)) refl)

module LiquidAssets where
  open Transfers

  bank cash : Fin 2
  bank = zero
  cash = suc zero

  liquid : Fin 2 → Fin 1
  liquid _ = zero

  module Consolidation = Compare liquid id

  euros = 40 ∷ []

  movement : Visible euros cash bank
  movement = Equivalence.from (transfer euros cash bank) ((λ ()) , (λ ()))

  invisible : ¬ Visible euros (liquid cash) (liquid bank)
  invisible seen = proj₂ (Equivalence.to (transfer euros (liquid cash) (liquid bank)) seen) refl

  gross : Accounting.swapRow 1 1 euros (liquid cash) (liquid bank) zero ≡ (euros // euros)
  gross = refl

  ambiguous : Consolidation.Report.Ambiguous zero
  ambiguous = cash , (cash , refl , refl) , bank , refl , λ ()
