{-# OPTIONS --safe #-}

module Pacioli.Financial where

open import Algebra.Bundles using (AbelianGroup)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F; 4F)
open import Data.Integer.Base using (ℤ; _+_; _-_)
open import Data.Integer.Properties using (+-assoc)
open import Data.Nat.Base using (ℕ)
open import Data.Vec.Functional using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≗_; sym; trans; cong; cong₂; module ≡-Reasoning)

open import Pacioli.Accounting using (module Columns)
open import Pacioli.Core using (Orientation; DB; CB; _//_; debit; credit)
open import Pacioli.Ledger using (module Bookkeeping)
open import Pacioli.Reporting using (module Reporting)

module Financial where
  -- An account's role in a statement need not be its usual reading. For
  -- example a debit to sales returns reduces the credit balance of revenue.
  Role = Fin 5

  module Roles where
    pattern asset     = 0F
    pattern liability = 1F
    pattern capital   = 2F
    pattern revenue   = 3F
    pattern expense   = 4F

    normal : Role → Orientation
    normal = DB ∷ CB ∷ CB ∷ CB ∷ DB ∷ []

  toSheet toIncome : Role → Fin 3
  --          A    L    K    R    X
  toSheet  = 0F ∷ 1F ∷ 2F ∷ 2F ∷ 2F ∷ []    -- A, L, equity
  toIncome = 0F ∷ 0F ∷ 0F ∷ 1F ∷ 2F ∷ []    -- profit, R, X

  record BalanceSheet : Set where
    constructor position
    field assets liabilities equity : ℤ

  record IncomeStatement : Set where
    constructor income
    field revenue expenses profit : ℤ

  record Statements : Set where
    constructor statements
    field
      opening : BalanceSheet
      activity : IncomeStatement
      directEquity : ℤ
      closing : BalanceSheet

  open BalanceSheet
  open IncomeStatement

  Balances : BalanceSheet → Set
  Balances s = assets s ≡ liabilities s + equity s

  record Linked (p : Statements) : Set where
    open Statements p
    field
      opening-balances : Balances opening
      profit-earned : profit activity ≡ revenue activity - expenses activity
      roll-forward : equity closing ≡ equity opening + directEquity + profit activity
      closing-balances : Balances closing

  module Totals (m : ℕ) where
    open Reporting m
    private
      module Five = Bookkeeping m 5
      module Three = Bookkeeping m 3
      module V = Five.R
      module P = Columns.P m
      module G = AbelianGroup P.abelianGroup
      open G using (_∙_; _≈_; ε; _⁻¹)
      open import Algebra.Properties.AbelianGroup P.abelianGroup using (inverseˡ-unique; inverseʳ-unique)
      open V using (readVector; toℤᵛ-cong; toℤᵛ-inverse)
      module Credit = V.ToℤᵛGroup.IsGroupIsomorphism (V.reading-iso CB)

    sheet incomeStatement : Five.Ledger → Three.Ledger
    sheet = Along.ledger toSheet
    incomeStatement = Along.ledger toIncome

    private
      -- The singleton lines survive intact, including both columns.
      sheet-lines : ∀ f → collect toSheet f ≗
        (f 0F ∷ f 1F ∷ (f 2F ∙ (f 3F ∙ f 4F)) ∷ [])
      sheet-lines f 0F = sum-δ {5} 0F (f 0F)
      sheet-lines f 1F = sum-δ {5} 1F (f 1F)
      sheet-lines f 2F = trans (Gross.identityˡ _) (trans (Gross.identityˡ _)
        (cong (λ x → f 2F ∙ (f 3F ∙ x)) (Gross.identityʳ (f 4F))))

      income-lines : ∀ f → collect toIncome f ≗
        ((f 0F ∙ (f 1F ∙ f 2F)) ∷ f 3F ∷ f 4F ∷ [])
      income-lines f 0F = cong (λ x → f 0F ∙ (f 1F ∙ x)) (sum-δ {3} 0F (f 2F))
      income-lines f 1F = sum-δ {5} 3F (f 3F)
      income-lines f 2F = sum-δ {5} 4F (f 4F)

      equity-columns : ∀ f → collect toSheet f 2F ≡ f 2F ∙ (collect toIncome f 1F ∙ collect toIncome f 2F)
      equity-columns f = trans (sheet-lines f 2F)
        (sym (cong (f 2F ∙_) (cong₂ _∙_ (income-lines f 1F) (income-lines f 2F))))

      cancel : ∀ x y z → x ∙ z ≡ y ∙ z → x ≡ y
      cancel (a // b) (c // d) (e // f) eq = cong₂ _//_
        (P.∙-cancelʳ e a c (cong debit eq)) (P.∙-cancelʳ f b d (cong credit eq))

    -- Even without balance, the two reports together determine every
    -- original column. Cancel the revenue and expense columns out of equity.
    jointly-gross : ∀ f g → collect toSheet f ≗ collect toSheet g →
      collect toIncome f ≗ collect toIncome g → f ≗ g
    jointly-gross f g s i 0F = trans (sym (sheet-lines f 0F)) (trans (s 0F) (sheet-lines g 0F))
    jointly-gross f g s i 1F = trans (sym (sheet-lines f 1F)) (trans (s 1F) (sheet-lines g 1F))
    jointly-gross f g s i 2F = cancel (f 2F) (g 2F) _ (trans (sym (equity-columns f))
      (trans (s 2F) (trans (equity-columns g) (cong (g 2F ∙_) (sym (cong₂ _∙_ (i 1F) (i 2F)))))))
    jointly-gross f g s i 3F = trans (sym (income-lines f 1F)) (trans (i 1F) (income-lines g 1F))
    jointly-gross f g s i 4F = trans (sym (income-lines f 2F)) (trans (i 2F) (income-lines g 2F))

    private
      trial : ∀ b → let t = Three.entries b in t 0F ∙ (t 1F ∙ t 2F) ≈ ε
      trial (Three.ledger t ok) = G.trans (G.∙-congˡ (G.∙-congˡ (G.sym (G.identityʳ _)))) ok

      -- In debit-minus-credit notation E = K − P.
      equity-source : ∀ b → Three.entries (sheet b) 2F ≈
        Five.entries b 2F ∙ (Three.entries (incomeStatement b) 0F ⁻¹)
      equity-source b = G.trans (G.reflexive (equity-columns (Five.entries b)))
        (G.∙-congˡ (inverseʳ-unique _ _ (trial (incomeStatement b))))

    -- At net balances the two reports are independent. Given any balanced
    -- pair on the same span, superpose them with E and P meeting at K.
    join : Three.Ledger → Three.Ledger → Five.Ledger
    join (Three.ledger s bs) (Three.ledger i bi) = Five.ledger
      (s 0F ∷ s 1F ∷ (s 2F ∙ i 0F) ∷ i 1F ∷ i 2F ∷ [])
      (G.trans (G.∙-congˡ (G.∙-congˡ (G.trans (G.assoc _ _ _) (G.∙-congˡ bi)))) bs)

    sheet-join : ∀ s i j → Three.entries (sheet (join s i)) j ≈ Three.entries s j
    sheet-join s i 0F = G.reflexive (sheet-lines (Five.entries (join s i)) 0F)
    sheet-join s i 1F = G.reflexive (sheet-lines (Five.entries (join s i)) 1F)
    sheet-join s i 2F = G.trans (G.reflexive (sheet-lines (Five.entries (join s i)) 2F))
      (G.trans (G.assoc _ _ _) (G.trans (G.∙-congˡ (trial i)) (G.identityʳ _)))

    income-join : ∀ s i j → Three.entries (incomeStatement (join s i)) j ≈ Three.entries i j
    income-join s i 0F = G.trans (G.reflexive (income-lines (Five.entries (join s i)) 0F))
      (G.trans (G.∙-congˡ (G.sym (G.assoc _ _ _)))
        (G.trans (G.sym (G.assoc _ _ _)) (G.trans (G.∙-congʳ (trial s)) (G.identityˡ _))))
    income-join s i 1F = G.reflexive (income-lines (Five.entries (join s i)) 1F)
    income-join s i 2F = G.reflexive (income-lines (Five.entries (join s i)) 2F)

    join-reports : ∀ b j → Five.entries (join (sheet b) (incomeStatement b)) j ≈ Five.entries b j
    join-reports b 0F = G.reflexive (sheet-lines (Five.entries b) 0F)
    join-reports b 1F = G.reflexive (sheet-lines (Five.entries b) 1F)
    join-reports b 2F = G.trans (G.∙-congʳ (equity-source b))
      (G.trans (G.assoc _ _ _) (G.trans (G.∙-congˡ (G.inverseˡ _)) (G.identityʳ _)))
    join-reports b 3F = G.reflexive (income-lines (Five.entries b) 1F)
    join-reports b 4F = G.reflexive (income-lines (Five.entries b) 2F)

    -- All six figures come from actual accounts. In particular the profit
    -- line reads A, L and K together, without looking at R or X.
    balanceSheet : Five.Ledger → Fin m → BalanceSheet
    balanceSheet b u = position (readVector DB (s 0F) u) (readVector CB (s 1F) u) (readVector CB (s 2F) u)
      where s = Three.entries (sheet b)

    performance : Five.Ledger → Fin m → IncomeStatement
    performance b u = income (readVector CB (i 1F) u) (readVector DB (i 2F) u) (readVector DB (i 0F) u)
      where i = Three.entries (incomeStatement b)

    capital : Five.Ledger → Fin m → ℤ
    capital b = readVector CB (Five.entries b Roles.capital)

    private
      three-lines : ∀ b u → let t = Three.entries b in
        readVector DB (t 0F) u ≡ readVector CB (t 1F) u + readVector CB (t 2F) u
      three-lines b u = trans (toℤᵛ-cong _ _ (inverseˡ-unique _ _ (trial b)) u)
        (Credit.∙-homo (Three.entries b 1F) (Three.entries b 2F) u)

    balances : ∀ b u → Balances (balanceSheet b u)
    balances b = three-lines (sheet b)

    earned : ∀ b u → let p = performance b u in profit p ≡ revenue p - expenses p
    earned b u = trans (three-lines (incomeStatement b) u)
      (cong (revenue (performance b u) +_) (toℤᵛ-inverse (Three.entries (incomeStatement b) 2F) u))

    equity-split : ∀ b u → equity (balanceSheet b u) ≡ capital b u + profit (performance b u)
    equity-split b u = trans (Credit.⟦⟧-cong (equity-source b) u)
      (Credit.∙-homo (Five.entries b 2F) (Three.entries (incomeStatement b) 0F ⁻¹) u)

    -- Position is cumulative, performance is a flow. No assumption that
    -- revenue or expenses had been cleared at the opening boundary.
    period : Five.Ledger → Five.Ledger → Five.Ledger → Fin m → Statements
    period start change finish u = statements (balanceSheet start u) (performance change u)
      (capital change u) (balanceSheet finish u)

    linked : ∀ start change finish →
      (∀ a → Five.entries finish a ≡ Five.entries start a ∙ Five.entries change a) →
      ∀ u → Linked (period start change finish u)
    linked start change finish added u = record
      { opening-balances = balances start u
      ; profit-earned = earned change u
      ; roll-forward = begin
          net finish                 ≡⟨ cong (λ t → readVector CB t u) columns ⟩
          readVector CB (e start ∙ e change) u
                                     ≡⟨ Credit.∙-homo (e start) (e change) u ⟩
          net start + net change     ≡⟨ cong (net start +_) (equity-split change u) ⟩
          net start + (k + p)        ≡⟨ +-assoc (net start) k p ⟨
          net start + k + p          ∎
      ; closing-balances = balances finish u
      }
      where
      open ≡-Reasoning
      e = λ b → Three.entries (sheet b) 2F
      net = λ b → equity (balanceSheet b u)
      k = capital change u
      p = profit (performance change u)
      columns = trans (collect-cong toSheet added 2F)
        (collect-∙ toSheet (Five.entries start) (Five.entries change) 2F)
