{-# OPTIONS --safe #-}

module Pacioli.Financial where

open import Algebra.Bundles using (AbelianGroup)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F; 4F)
open import Data.Integer.Base using (ℤ; _+_; _-_)
open import Data.Integer.Properties using (+-assoc; +-comm; +-0-abelianGroup)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (proj₁; proj₂; _,_)
open import Data.Unit.Base using (tt)
import Data.Vec.Base as Vec
open import Data.Vec.Functional using ([]; _∷_)
open import Function.Bundles using (_⇔_; mk⇔; Equivalence)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≗_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable.Core using (toWitness)

open import Pacioli.Accounting using (module Columns)
open import Pacioli.Companion using (module Companion)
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

  module Closing where
    carry : Fin 3 → Role
    carry = Roles.asset ∷ Roles.liability ∷ Roles.capital ∷ []

    covers : ∀ i → toSheet (carry i) ≡ i
    covers 0F = refl
    covers 1F = refl
    covers 2F = refl

    module Income = Companion toSheet carry covers toIncome

    shape : Income.Shape
    shape = toWitness {a? = Income.shape?} tt

    -- Even testing the two laws in just one commodity forces the partition,
    -- whatever the number, names and order of the candidate's lines.
    module Candidate {l : ℕ} (r : Role → Fin l) where
      private module Test = Companion toSheet carry covers r
      open Test.Balances 1 public using (Erased; Together)

      unique : Erased → Together → ∀ i j → toIncome i ≡ toIncome j ⇔ r i ≡ r j
      unique erased joint i j = mk⇔ (Income.finest shape r (proj₁ other) i j)
        (Test.finest other toIncome (proj₁ shape) i j)
        where
        module One = Test.Balances.Probe 1 (1 Vec.∷ Vec.[]) (λ ())
        other = Equivalence.from One.characterisation (erased , joint)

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

  -- Recover the period's five signed movements without the journal or even
  -- the direct equity line. Both positions are needed to remove the past.
  reconstruct : BalanceSheet → IncomeStatement → BalanceSheet → Role → ℤ
  reconstruct o p c = (assets c - assets o) ∷ (liabilities c - liabilities o) ∷
    (equity c - equity o - profit p) ∷ revenue p ∷ expenses p ∷ []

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
    join-reports b = Closing.Income.Balances.together m (proj₂ Closing.shape)
      (join s i) b (sheet-join s i) (income-join s i)
      where s = sheet b; i = incomeStatement b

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

    -- Keep only the opening position and post this period from zero.
    carry : BalanceSheet → Five.Ledger → Fin m → Statements
    carry o change u = statements o (performance change u) (capital change u)
      (position (assets o + assets d) (liabilities o + liabilities d) (equity o + equity d))
      where d = balanceSheet change u

    carry-linked : ∀ o → Balances o → ∀ change u → Linked (carry o change u)
    carry-linked o ok change u = record
      { opening-balances = ok
      ; profit-earned = earned change u
      ; roll-forward = trans (cong (equity o +_) (equity-split change u))
          (sym (+-assoc (equity o) (capital change u) (profit (performance change u))))
      ; closing-balances = trans (cong₂ _+_ ok (balances change u))
          (medial (liabilities o) (equity o) (liabilities d) (equity d))
      }
      where
      d = balanceSheet change u
      open import Algebra.Properties.CommutativeSemigroup
        (AbelianGroup.commutativeSemigroup +-0-abelianGroup) using (medial)

    module _ (start change finish : Five.Ledger)
      (added : ∀ a → Five.entries finish a ≡ Five.entries start a ∙ Five.entries change a)
      (u : Fin m) where
      private
        o = balanceSheet start u
        d = balanceSheet change u
        c = balanceSheet finish u
        p = performance change u

        line = λ b j → Three.entries (sheet b) j
        posted : ∀ side j → readVector side (line finish j) u ≡
          readVector side (line start j) u + readVector side (line change j) u
        posted side j = trans (cong (λ t → readVector side t u) columns)
          (V.ToℤᵛGroup.IsGroupIsomorphism.∙-homo (V.reading-iso side) (line start j) (line change j) u)
          where
          columns = trans (collect-cong toSheet added j)
            (collect-∙ toSheet (Five.entries start) (Five.entries change) j)

      carried : period start change finish u ≡ carry o change u
      carried = cong (statements o p (capital change u))
        (cong₂ (λ f z → f z) (cong₂ position (posted DB 0F) (posted CB 1F)) (posted CB 2F))

      linked : Linked (period start change finish u)
      linked = subst Linked (sym carried) (carry-linked o (balances start u) change u)

      private
        open import Algebra.Properties.AbelianGroup +-0-abelianGroup using (x≈z//y)

        delta : ∀ a b z → z ≡ a + b → z - a ≡ b
        delta a b z eq = sym (x≈z//y b a z (trans (+-comm b a) (sym eq)))

      -- The converse: two balance sheets and the intervening income
      -- statement recover precisely the net amounts posted to the five roles.
      recovered : ∀ r → reconstruct o p c r ≡ Five.decode Roles.normal (Five.entries change) r u
      recovered 0F = trans (delta (assets o) (assets d) (assets c) (posted DB 0F))
        (cong (λ t → readVector DB t u) (sheet-lines (Five.entries change) 0F))
      recovered 1F = trans (delta (liabilities o) (liabilities d) (liabilities c) (posted CB 1F))
        (cong (λ t → readVector CB t u) (sheet-lines (Five.entries change) 1F))
      recovered 2F = trans (cong (_- profit p) (delta (equity o) (equity d) (equity c) (posted CB 2F)))
        (sym (x≈z//y (capital change u) (profit p) (equity d) (sym (equity-split change u))))
      recovered 3F = cong (λ t → readVector CB t u) (income-lines (Five.entries change) 1F)
      recovered 4F = cong (λ t → readVector DB t u) (income-lines (Five.entries change) 2F)
