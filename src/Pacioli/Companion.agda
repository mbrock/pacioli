{-# OPTIONS --safe #-}

module Pacioli.Companion where

open import Algebra.Bundles using (AbelianGroup)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_; all?)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Vec.Base using (replicate; _∷_; [])
open import Function.Base using (_∘_; id)
open import Function.Bundles using (_⇔_; mk⇔; Equivalence)
open import Relation.Binary.PropositionalEquality.Core as Eq using (_≡_; _≢_; _≗_; cong)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no; ¬?; _×?_; _→?_; decidable-stable)

open import Pacioli.Accounting using (module Accounting)
open import Pacioli.Ledger using (module Bookkeeping)
open import Pacioli.Reconciliation using (module Reconciliation)
open import Pacioli.Reporting using (module Reporting)
open import Pacioli.Transfers using (module Transfers)

-- q is the position report, s chooses the accounts carried forward.
-- What must a second report r look like if closing is to erase it and
-- the two reports together are to recover all the original balances?
module Companion {n k l : ℕ} (q : Fin n → Fin k) (s : Fin k → Fin n)
  (covers : q ∘ s ≗ id) (r : Fin n → Fin l) where

  Pools Singles Shape : Set
  Pools = ∀ a b → r (s a) ≡ r (s b)
  Singles = ∀ i → s (q i) ≢ i → ∀ a → r i ≡ r a → i ≡ a
  Shape = Pools × Singles

  shape? : Dec Shape
  shape? = (all? λ a → all? λ b → r (s a) ≟ r (s b)) ×?
    (all? λ i → ¬? (s (q i) ≟ i) →? (all? λ a → (r i ≟ r a) →? (i ≟ a)))

  -- This partition refines every other one that pools the carriers.
  finest : Shape → ∀ {h} (p : Fin n → Fin h) → (∀ a b → p (s a) ≡ p (s b)) →
    Transfers.Compare.Refines r p
  finest (_ , singles) p pool i j eq with s (q i) ≟ i | s (q j) ≟ j
  ... | no temp | _ = cong p (singles i temp j eq)
  ... | yes _ | no temp = cong p (Eq.sym (singles j temp i (Eq.sym eq)))
  ... | yes a | yes b = Eq.trans (cong p (Eq.sym a)) (Eq.trans (pool (q i) (q j)) (cong p b))

  module Balances (m : ℕ) where
    private
      module A = Accounting m n
      module K = Bookkeeping m k
      module L = Bookkeeping m l
      module Q = Reconciliation m q
      module R = Reconciliation m r
      module C = Q.Using s covers
      open Bookkeeping m n using (Ledger; ledger; entries)
      open Reporting m
      open AbelianGroup A.P.abelianGroup
      open import Algebra.Properties.AbelianGroup A.P.abelianGroup using (inverseˡ-unique)

    Erased Together : Set
    Erased = ∀ b → C.Cleared b → ∀ j → collect r (entries b) j ≈ ε
    Together = ∀ b c → Q.SameReport b c → R.SameReport b c → ∀ i → entries b i ≈ entries c i

    -- The closing journal alone carries the opposite of every line of r.
    reversed : Pools → ∀ b j → collect r (entries b) j ≈ collect r (C.adjustment b) j ⁻¹
    reversed pool b j = inverseˡ-unique _ _ (trans (sym (reflexive (collect-∙ r f d j)))
      (trans (collect-net r (λ i → f i ∙ d i) (collect s g) (C.offset b) j)
        (trans (reflexive (collect-∘ s r g j)) (pooled (r ∘ s) pool g (K.balanced x) j))))
      where
      f = entries b
      d = C.adjustment b
      x = Along.ledger q b
      g = K.entries x

    -- A report erased by closing can read no more than the temporary balances.
    enough : Pools → ∀ b c → C.SameTemporary b c → R.SameReport b c
    enough pool b c same j = trans (reversed pool b j)
      (trans (⁻¹-cong (reflexive (collect-cong r (C.adjustment-cong b c same) j)))
        (sym (reversed pool c j)))

    erases : Pools → Erased
    erases pool b clear j = trans (enough pool b empty clear j) (reflexive (collect-ε r j))
      where empty = ledger (λ _ → ε) (A.total-ε n)

    reads : Singles → ∀ b c → R.SameReport b c → C.SameTemporary b c
    reads singles b c same i temp = trans (sym (reflexive (line b)))
      (trans (same (r i)) (reflexive (line c)))
      where line = λ x → collect-singleton r (entries x) i (singles i temp)

    together : Singles → Together
    together singles b c pos inc = C.determines b c pos (reads singles b c inc)

    exact : Shape → ∀ b c → R.SameReport b c ⇔ C.SameTemporary b c
    exact (pool , singles) b c = mk⇔ (reads singles b c) (enough pool b c)

    -- Given a representative for each line of r, *any* two balanced net
    -- reports fit. Put y on its representatives, then correct its position
    -- to x by posting only on the carriers: Ty + S(−QTy + x).
    module Split (shape : Shape) (t : Fin l → Fin n) (section : r ∘ t ≗ id) where
      private
        module B = Accounting m k
        open import Algebra.Properties.AbelianGroup A.P.abelianGroup using ()
          renaming (\\-leftDividesˡ to repair)

        base : L.Ledger → A.Tx
        base y = Along.transaction t (L.entries y , L.balanced y)

        correction : K.Ledger → L.Ledger → B.Tx
        correction x y = B.post (B.reverse (Along.transaction q (base y))) (K.entries x , K.balanced x)

      join : K.Ledger → L.Ledger → Ledger
      join x y = ledger (proj₁ sum) (proj₂ sum)
        where sum = A.post (base y) (Along.transaction s (correction x y))

      position : ∀ x y j → collect q (entries (join x y)) j ≈ K.entries x j
      position x y j = trans (reflexive (collect-∙ q (proj₁ (base y)) (collect s d) j))
        (trans (∙-congˡ (reflexive (Quotient.section q s covers d j))) (repair _ _))
        where d = proj₁ (correction x y)

      activity : ∀ x y j → collect r (entries (join x y)) j ≈ L.entries y j
      activity x y j = trans (enough (proj₁ shape) (join x y) (Along.ledger t y) untouched j)
        (reflexive (Quotient.section r t section (L.entries y) j))
        where
        untouched : C.SameTemporary (join x y) (Along.ledger t y)
        untouched i temp = trans (∙-congˡ (reflexive (C.off (proj₁ (correction x y)) i temp))) (identityʳ _)

      round-trip : ∀ b → let x = Along.ledger q b; y = Along.ledger r b in
        ∀ i → entries (join x y) i ≈ entries b i
      round-trip b = together (proj₂ shape) (join x y) b (position x y) (activity x y)
        where x = Along.ledger q b; y = Along.ledger r b

    -- To infer the grouping from behaviour we need at least one nonzero
    -- amount. With no commodities all balance observations are identical.
    module Probe (x : A.Amount) (nonzero : x ≢ replicate m 0) where
      private
        -- Try a transfer between two carriers. These books are already closed.
        must-pool : Erased → Pools
        must-pool erased a b = decidable-stable (r (s a) ≟ r (s b)) λ diff →
          nonzero (Transfers.external x (r (s a)) (r (s b)) diff (invisible (r (s a))))
          where
          f = Accounting.swapRow m k x a b
          book = Along.ledger s (K.ledger f (Accounting.swapBalanced m k x a b))
          clear : C.Cleared book
          clear i temp = reflexive (C.off f i temp)
          invisible : ∀ j → Accounting.swapRow m l x (r (s a)) (r (s b)) j ≈ ε
          invisible j = trans (sym (reflexive (Eq.trans (collect-∘ s r f j)
            (collect-swap (r ∘ s) x a b j)))) (erased book clear j)

        -- If r hides a transfer out of a temporary, compare the transfer with
        -- its own closed position. Both reports agree, but that account moved.
        must-separate : Erased → Together → Singles
        must-separate erased joint i temp a eq = decidable-stable (i ≟ a) λ diff →
          nonzero (Transfers.external x i a diff (trans (joint b c sameQ sameR i) (clear i temp)))
          where
          b = ledger (A.swapRow x i a) (A.swapBalanced x i a)
          g = collect q (entries b)
          c = Along.ledger s (Along.ledger q b)
          clear : C.Cleared c
          clear j h = reflexive (C.off g j h)
          sameQ : Q.SameReport b c
          sameQ j = sym (reflexive (Quotient.section q s covers g j))
          sameR : R.SameReport b c
          sameR j = trans (reflexive (collect-swap r x i a j))
            (trans hidden (sym (erased c clear j)))
            where
            hidden : Accounting.swapRow m l x (r i) (r a) j ≈ ε
            hidden rewrite eq = Transfers.internal x (r a) j

      erasure : Pools ⇔ Erased
      erasure = mk⇔ erases must-pool

      characterisation : Shape ⇔ (Erased × Together)
      characterisation = mk⇔ (λ { (pool , singles) → erases pool , together singles })
        (λ { (erased , joint) → must-pool erased , must-separate erased joint })

-- Give the income report its own choice of carriers t. Can we exchange
-- the roles of the two reports? This depends on where t puts profit.
module Reciprocity {n k l : ℕ} (q : Fin n → Fin k) (s : Fin k → Fin n) (qs : q ∘ s ≗ id)
  (r : Fin n → Fin l) (t : Fin l → Fin n) (rt : r ∘ t ≗ id) (pair : Companion.Shape q s qs r) where
  module Other = Companion r t rt q

  p u pivot : Fin n → Fin n
  p = s ∘ q
  u = t ∘ r
  pivot = u ∘ p

  one-pivot : ∀ i j → pivot i ≡ pivot j
  one-pivot i j = cong t (proj₁ pair (q i) (q j))

  Commute : Set
  Commute = p ∘ u ≗ u ∘ p

  private
    -- Neither end of a move under u can be a temporary: those are singletons.
    within : ∀ i → u i ≢ i → p i ≡ i × p (u i) ≡ u i
    within i moved =
      decidable-stable (p i ≟ i) (λ temp → moved (Eq.sym (proj₂ pair i temp (u i) (Eq.sym (rt (r i)))))) ,
      decidable-stable (p (u i) ≟ u i) (λ temp → moved (proj₂ pair (u i) temp i (rt (r i))))

    carrier : ∀ i → p (pivot i) ≡ pivot i
    carrier i with u (p i) ≟ p i
    ... | yes eq rewrite eq = cong s (qs (q i))
    ... | no moved = proj₂ (within (p i) moved)

  commutes : Other.Pools → Commute
  commutes pool i = Eq.trans (cong s (pool (r i) (r (p i)))) (carrier i)

  module Balances (m : ℕ) where
    private
      module A = Accounting m n
      module C = Reconciliation.Using m r t rt
      open Bookkeeping m n using (Entries; Ledger; entries; balanced)
      open Reporting m
      open AbelianGroup A.P.abelianGroup
      open import Algebra.Properties.AbelianGroup A.P.abelianGroup using (identityˡ-unique)

    position activity : Entries → Entries
    position f = collect s (collect q f)
    activity f = collect t (collect r f)

    -- The overlap is exactly the position of the lifted activity. This
    -- counts every debit and credit, even on an unbalanced row.
    gross : ∀ f i → position f i ∙ activity f i ≡ f i ∙ collect (p ∘ u) f i
    gross f i = Eq.trans (Eq.cong₂ _∙_ (collect-∘ q s f i) (collect-∘ r t f i))
      (collect-overlap p u within f i)

    -- In the reciprocal case the entire extra copy is on one account.
    trial : Commute → ∀ a f i → position f i ∙ activity f i ≡ f i ∙ A.δ (pivot a) (A.total f) i
    trial same a f i = Eq.trans (gross f i) (cong (f i ∙_)
      (Eq.trans (collect-map (λ j → Eq.trans (same j) (one-pivot j a)) f i) (collect-const (pivot a) f i)))

    Superpose : Set
    Superpose = ∀ (b : Ledger) i → let f = entries b in position f i ∙ activity f i ≈ f i

    net : Commute → Superpose
    net same b i = trans (reflexive (gross f i)) (trans (∙-congˡ
      (trans (reflexive (collect-map same f i)) (pooled pivot one-pivot f (balanced b) i))) (identityʳ _))
      where f = entries b

    -- Conversely, on books already cleared towards activity, adding back
    -- the position must do nothing. This forces all its lines to be zero.
    private
      erased : Superpose → Other.Balances.Erased m
      erased add b clear j = trans (sym (reflexive (Quotient.section q s qs (collect q f) j)))
        (trans (collect-net q (position f) (λ _ → ε) zero j) (reflexive (collect-ε q j)))
        where
        f = entries b
        zero : ∀ i → position f i ≈ ε
        zero i = identityˡ-unique _ _ (trans (∙-congˡ (Equivalence.to (C.fixed b) clear i)) (add b i))

    reciprocal : ∀ x → x ≢ replicate m 0 → Other.Shape ⇔ Superpose
    reciprocal x nz = mk⇔ (λ shape → net (commutes (proj₁ shape))) λ add →
      Equivalence.from (Other.Balances.Probe.characterisation m x nz)
        (erased add , λ b c inc pos → Companion.Balances.together q s qs r m (proj₂ pair) b c pos inc)

  -- A single test commodity suffices to turn the balance law back into
  -- a theorem about the names, including on an empty chart.
  symmetry : Other.Shape ⇔ Commute
  symmetry = mk⇔ (λ shape → commutes (proj₁ shape))
    (λ same → Equivalence.from (Balances.reciprocal 1 (1 ∷ []) (λ ())) (Balances.net 1 same))
