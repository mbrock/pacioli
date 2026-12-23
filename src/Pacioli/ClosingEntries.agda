{-# OPTIONS --safe #-}

module Pacioli.ClosingEntries where

open import Algebra.Bundles using (AbelianGroup)
open import Data.Fin.Properties using (all?)
open import Data.Integer.Base using (ℤ; _+_; -_)
open import Data.Integer.Properties using (_≟_; +-0-abelianGroup; +-identityʳ; +-inverseˡ)
open import Data.List.Base using (length)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Product.Function.NonDependent.Propositional using (_×-⇔_)
open import Data.String.Base using (String)
open import Function.Bundles using (_⇔_; mk⇔; Equivalence)
open import Function.Construct.Composition using (_⇔-∘_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; sym; cong)
open import Relation.Nullary.Decidable.Core using (Dec; _×?_; map′; True; toWitness)

open import Pacioli.Companion using (module Companion; module Reciprocity)
open import Pacioli.Ledger using (module Bookkeeping)
open import Pacioli.Reports public

Companions : ∀ {source} → Report source → Report source → Set
Companions position income = True (Companion.shape? Q.bucket Q.representative Q.covers (Report.bucket income))
  where module Q = Report position

-- Check the two charts once. The names and normal readings are up to the
-- bookkeeper. Only the position report's choice of carriers matters here.
module Paired {source : Chart} (position income : Report source) {{ok : Companions position income}} where
  module Position = View position
  module Income = View income

  private
    module Source = Books source
    module Test = Companion Position.bucket Position.representative Position.covers Income.bucket
    module Net = Test.Balances (length (Chart.units source))
    shape = toWitness {a? = Test.shape?} ok
    open import Algebra.Properties.AbelianGroup +-0-abelianGroup using (identityʳ-unique; inverseˡ-unique)

  -- The isolated closing journal gives every signed income line in reverse.
  fromClose : Source.Journal → Income.AccountName → Income.Commodity → ℤ
  fromClose cs a u = - Income.balance (Income.project cs) a u

  Fits : Income.Journal → Source.Journal → Set
  Fits summary cs = Position.Agreement cs [] × (∀ a u → fromClose cs a u ≡ Income.balance summary a u)

  audit? : ∀ summary cs → Dec (Fits summary cs)
  audit? summary cs = matches? Position.target (Position.balance (Position.project cs)) (Position.balance [])
    ×? matches? Income.target (fromClose cs) (Income.balance summary)
    where
    matches? : ∀ book (f g : Books.AccountName book → Books.Commodity book → ℤ) →
      Dec (∀ a u → f a u ≡ g a u)
    matches? book f g = map′ (λ { ok (named i) (named j) → ok i j })
      (λ eq i j → eq (named i) (named j))
      (all? λ i → all? λ j → f (named i) (named j) ≟ g (named i) (named j))

  private
    reset : ∀ js → Position.Cleared js ⇔ Income.Agreement js []
    reset js = mk⇔
      (λ clear → Equivalence.to (Income.agreement js []) (Net.enough (proj₁ shape) b z clear))
      (λ same → Net.reads (proj₂ shape) b z (Equivalence.from (Income.agreement js []) same))
      where b = Source.close js; z = Source.close []

  -- This test needs only the proposed entries and the pre-close income
  -- statement. We need not know the old position to check that it didn't move.
  audit : ∀ js summary → Income.SameBalances summary (Income.project js) →
    ∀ cs → Position.IsClose js cs ⇔ Fits summary cs
  audit js summary matches cs = preserves ×-⇔ reverses
    where
    preserves : Position.Agreement (js ++ cs) js ⇔ Position.Agreement cs []
    preserves = mk⇔
      (λ same a u → trans (identityʳ-unique _ _ (trans (sym (Position.projected-sum js cs a u)) (same a u)))
        (sym (Position.balance-empty a u)))
      (λ silent a u → trans (Position.projected-sum js cs a u)
        (trans (cong (Position.balance (Position.project js) a u +_)
          (trans (silent a u) (Position.balance-empty a u))) (+-identityʳ _)))

    reverses : Position.Cleared (js ++ cs) ⇔ (∀ a u → fromClose cs a u ≡ Income.balance summary a u)
    reverses = mk⇔
      (λ zero a u → sym (trans (matches a u) (inverseˡ-unique _ _ (trans (sym (Income.projected-sum js cs a u))
        (trans (zero a u) (Income.balance-empty a u))))))
      (λ read a u → trans (Income.projected-sum js cs a u)
        (trans (cong (_+ Income.balance (Income.project cs) a u) (sym (trans (read a u) (matches a u))))
          (trans (+-inverseˡ (Income.balance (Income.project cs) a u)) (sym (Income.balance-empty a u)))))
      ⇔-∘ reset (js ++ cs)

  -- At fixed labels the exact list contains neither more nor less
  -- information than the net income lines.
  receipt : ∀ date memo js ks → Income.Agreement js ks ⇔
    (Position.closing date memo js ≡ Position.closing date memo ks)
  receipt date memo js ks = mk⇔
    (λ same → Position.closing-cong date memo js ks (Net.reads (proj₂ shape) (Source.close js) (Source.close ks)
      (Equivalence.from (Income.agreement js ks) same)))
    (λ eq a u → trans (sym (read js a u))
      (trans (cong (λ cs → fromClose cs a u) eq) (read ks a u)))
    where
    read = λ es → proj₂ (Equivalence.to
      (audit es (Income.project es) (λ _ _ → refl) (Position.closing date memo es))
      (Position.unchanged date memo es , Position.cleared date memo es))

  -- Test the boundary after any one later period. Position should read
  -- the whole history without the close; the next close, just that period.
  boundary : ∀ date memo js cs later → Position.IsClose js cs ⇔
    (Position.Agreement ((js ++ cs) ++ later) (js ++ later) ×
     (Position.closing date memo ((js ++ cs) ++ later) ≡ Position.closing date memo later))
  boundary date memo js cs later = Position.agreement-after (js ++ cs) js later ×-⇔
    (receipt date memo ((js ++ cs) ++ later) later ⇔-∘
      (Income.agreement-after (js ++ cs) [] later ⇔-∘ reset (js ++ cs)))

  -- Generate the actual entries from just a balanced summary. Any books
  -- with these income balances will do, so use the chosen representatives.
  fromIncome : (date memo : String) → Income.Journal → Source.Journal
  fromIncome date memo summary = Position.closing date memo (Income.lift summary)

  round-trip : ∀ date memo summary → Fits summary (fromIncome date memo summary)
  round-trip date memo summary = Equivalence.to
    (audit js summary (λ a u → sym (Income.project-lift summary a u)) (fromIncome date memo summary))
    (Position.unchanged date memo js , Position.cleared date memo js)
    where js = Income.lift summary

  from-income : ∀ date memo js summary → Income.SameBalances summary (Income.project js) →
    fromIncome date memo summary ≡ Position.closing date memo js
  from-income date memo js summary same = Equivalence.to (receipt date memo (Income.lift summary) js)
    (λ a u → trans (Income.project-lift summary a u) (same a u))

  -- If the reports work both ways, closing the SAME journal once each
  -- way produces the two halves of a complete reversal, even by hand.
  reversal : {{back : Companions income position}} → ∀ js cs ds →
    Position.IsClose js cs → Income.IsClose js ds → Source.SameBalances ((js ++ cs) ++ ds) []
  reversal {{back}} js cs ds first second = Equivalence.to (Source.same-balances ((js ++ cs) ++ ds) []) λ i →
    G.trans (G.reflexive (Source.close-sum (js ++ cs) ds i))
      (identityˡ-unique _ _ (G.trans (G.assoc _ _ _) (G.trans
        (G.∙-cong (Position.normal-form js cs first i) (other i)) (split i))))
    where
    m = length (Chart.units source)
    module L = Bookkeeping m (length (Chart.accounts source))
    module G = AbelianGroup L.R.P.abelianGroup
    open import Algebra.Properties.AbelianGroup L.R.P.abelianGroup using (identityˡ-unique)
    module Both = Reciprocity Position.bucket Position.representative Position.covers
      Income.bucket Income.representative Income.covers shape
    module B = Both.Balances m
    commute = Equivalence.to Both.symmetry (toWitness {a? = Both.Other.shape?} back)
    split = B.net commute (Source.close js)
    other : ∀ i → L.entries (Source.close ds) i G.∙ L.entries (Source.close js) i G.≈
      B.activity (L.entries (Source.close js)) i
    other i = G.trans (G.comm _ _) (G.trans (G.sym (G.reflexive (Source.close-sum js ds i)))
      (Income.normal-form js ds second i))
