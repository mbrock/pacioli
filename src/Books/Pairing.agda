{-# OPTIONS --safe #-}

module Books.Pairing where

open import Pacioli.CrossCheck
open import Pacioli.Forest using (module Forest)
open import Data.Bool.Base using (true; false)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F; 4F)
open import Data.Integer.Base using (ℤ; +_; -_)
open import Data.List.Base using (List; tabulate)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Relation.Nullary.Decidable.Core public using (does)

loans : Chart
loans = chart
  ( account "Ada:A" DB ∷ account "Ada:B" DB
  ∷ account "Ben:A" DB ∷ account "Ben:B" DB
  ∷ account "pool"  CB ∷ [] ) ("page" ∷ [])

open Books loans public

byPerson byPage : Report loans
byPerson = by do
  group "Ada"  DB ("Ada:A" ∷ "Ada:B" ∷ [])
  group "Ben"  DB ("Ben:A" ∷ "Ben:B" ∷ [])
  group "pool" CB [ "pool" ]
  end
byPage = by do
  group "A"    DB ("Ada:A" ∷ "Ben:A" ∷ [])
  group "B"    DB ("Ada:B" ∷ "Ben:B" ∷ [])
  group "pool" CB [ "pool" ]
  end

module People = View byPerson
module Pages = View byPage
module Loans = CrossCheck byPerson byPage

-- The audit needs only the layout. Ask before issuing any loans.
at-risk : Loans.ambiguous ≡ "Ada:A" ∷ "Ada:B" ∷ "Ben:A" ∷ "Ben:B" ∷ []
at-risk = refl

keep : Loans.recommended ≡ "Ada:A" ∷ []
keep = refl

-- Two ways to issue the same pages. In both histories Ada returns A
-- and Ben returns B. Only one issue authorised those returns.
straight crossed returns : Journal
straight = do
  transaction "1" "Lend" do
    dr "Ada:A" 1 "page"
    dr "Ben:B" 1 "page"
    cr "pool"  2 "page"
    end
  end
crossed = do
  transaction "1" "Lend" do
    dr "Ada:B" 1 "page"
    dr "Ben:A" 1 "page"
    cr "pool"  2 "page"
    end
  end
returns = do
  transaction "2" "Ada returns A" do
    cr "Ada:A" 1 "page"
    dr "pool"  1 "page"
    end
  transaction "3" "Ben returns B" do
    cr "Ben:B" 1 "page"
    dr "pool"  1 "page"
    end
  end

right wrong : Journal
right = straight ++ returns
wrong = crossed ++ returns

-- The coincidence here is stronger than the general net theorem.
gross : Report loans → Journal → List (T-Account ℕ)
gross r js = tabulate (λ i → V.turnover (V.project js) (named i) "page")
  where module V = View r

same-people : gross byPerson straight ≡ gross byPerson crossed
same-people = refl

same-pages : gross byPage straight ≡ gross byPage crossed
same-pages = refl

same-people-end : gross byPerson right ≡ gross byPerson wrong
same-people-end = refl

same-pages-end : gross byPage right ≡ gross byPage wrong
same-pages-end = refl

clear-people : People.Agreement wrong []
clear-people (named 0F) (named 0F) = refl
clear-people (named 1F) (named 0F) = refl
clear-people (named 2F) (named 0F) = refl

clear-pages : Pages.Agreement wrong []
clear-pages (named 0F) (named 0F) = refl
clear-pages (named 1F) (named 0F) = refl
clear-pages (named 2F) (named 0F) = refl

authorised : minimumOpening right "Ada:A" "page" ≡ 0
authorised = refl

overdraft : minimumOpening wrong "Ada:A" "page" ≡ 1
overdraft = refl

-- A balanced page report saying 'none out' cannot match these people.
disagree : does (Loans.compatible? (People.project straight) []) ≡ false
disagree = refl

-- Hold both reports fixed. The one signed number on the receipt selects
-- a whole detailed book. No journal of the original issue is required.
module Out = Loans.From (People.project straight) (Pages.project straight) {{tt}}

withReceipt : ℤ → AccountName → ℤ
withReceipt x a = Out.restore (λ _ _ _ → x) a "page"

straight-B : withReceipt (+ 1) "Ben:B" ≡ + 1
straight-B = refl

crossed-B : withReceipt (+ 0) "Ben:B" ≡ + 0
crossed-B = refl

unphysical : withReceipt (+ 2) "Ada:B" ≡ - (+ 1)
unphysical = refl

module Returned = Loans.From [] [] {{tt}}

still-owed : Returned.restore (Loans.save wrong) "Ben:A" "page" ≡ + 1
still-owed = refl

-- Keep three lines but spend the second copy of the pool total on
-- the identity of A's borrower. The complement of B totals A.
pageA : Report loans
pageA = by do
  group "Ada:A" DB [ "Ada:A" ]
  group "Ben:A" DB [ "Ben:A" ]
  group "A out" CB ("pool" ∷ "Ada:B" ∷ "Ben:B" ∷ [])
  end

module PageA = View pageA
module Repaired = CrossCheck byPerson pageA

enough : Repaired.recommended ≡ []
enough = refl

independent : does Repaired.Shape.connected? ≡ true
independent = refl

-- Even with the borrower balances all zero, the report on A tells
-- us which borrower still owes B. The receipt has no entries.
module Tuesday = Repaired.From [] (PageA.project wrong) {{tt}}

owed-B : Tuesday.restore (Repaired.save []) "Ada:B" "page" ≡ + 1
owed-B = refl

-- The same audit on the actual reports from the closing chapter.
module Company where
  open import Books.YearEnd using (operating; balanceSheet)
  open import Books.Closing using (income; december; summary)
  module Roles = CrossCheck balanceSheet income
  module Detailed = CrossCheck (operating then balanceSheet) (operating then income)

  connected : does Roles.Shape.connected? ≡ true
  connected = refl

  tree : does (Roles.Shape.Graph.acyclic? Forest.none) ≡ true
  tree = refl

  no-receipt : Roles.recommended ≡ []
  no-receipt = refl

  empty : Roles.Receipt
  empty (named 0F) ()
  empty (named 1F) ()
  empty (named 2F) ()
  empty (named 3F) ()
  empty (named 4F) ()

  module Year = Roles.From december summary {{tt}}

  -- Neither of the two supplied summaries has a retained earnings line.
  retained : Year.restore empty "retained" "EUR" ≡ + 60
  retained = refl

  -- Composing with the eight-to-five report creates parallel edges.
  three-more : Detailed.recommended ≡ "consulting" ∷ "sales" ∷ "fees" ∷ []
  three-more = refl
