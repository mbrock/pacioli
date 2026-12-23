{-# OPTIONS --safe #-}

module Pacioli.Reconciliation where

open import Algebra.Bundles using (AbelianGroup)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base as Fin using (Fin; zero; suc)
import Data.Fin.Properties as Fin
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Nat.Base as ℕ using (ℕ)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (∃; _×_; _,_; proj₁)
open import Data.Vec.Base as Vec using (replicate)
import Data.Vec.Properties as Vec
open import Data.Vec.Functional using (Vector; tail)
open import Function.Base using (_∘_; id)
open import Function.Bundles using (_⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality.Core as Eq using (_≡_; _≢_; _≗_)
open import Relation.Nullary.Decidable as Dec using (Dec; yes; no)

open import Pacioli.Accounting using (module Accounting)
open import Pacioli.Core using (DB; CB; _//_; debit; credit)
open import Pacioli.Ledger using (module Bookkeeping)
open import Pacioli.Reporting using (module Reporting)
open import Pacioli.Transfers using (module Transfers)
open import Pacioli.Vectors using (module VectorIntegerReading)

-- Two detailed ledgers give the same net report exactly when a journal of
-- transfers within its lines can take the first to the second, account by account.
module Reconciliation (m : ℕ) {n k : ℕ} (q : Fin n → Fin k) where
  open Accounting m n using (module P; Amount; Tx; swap; swapRow; δ)
  open Bookkeeping m n using (Ledger; ledger; Entries; entries; Journal; postJournal)
  open Reporting m
  open VectorIntegerReading m using (T; toℤᵛ; fromℤᵛ; encode-read;
    toℤᵛ-cong; toℤᵛ-ε; fromℤᵛ-cong; fromℤᵛ-zero)
  open AbelianGroup P.abelianGroup
  open import Algebra.Consequences.Setoid setoid using (comm∧assoc⇒middleFour)
  open import Algebra.Properties.AbelianGroup P.abelianGroup using (x≈y⇒x∙y⁻¹≈ε; ∙-cancelʳ)
    renaming (\\-leftDividesˡ to cancel)

  record Transfer : Set where
    constructor move
    field
      amount : Amount
      dr cr : Fin n
      within : q dr ≡ q cr

  asTx : Transfer → Tx
  asTx (move x a b _) = swap x a b

  journal : List Transfer → Journal
  journal = map asTx

  SameReport : Ledger → Ledger → Set
  SameReport b c = ∀ j → collect q (entries b) j ≈ collect q (entries c) j

  sameReport? : ∀ b c → Dec (SameReport b c)
  sameReport? b c = Fin.all? λ j → Vec.≡-dec ℕ._≟_ _ _

  Reaches : Ledger → Ledger → List Transfer → Set
  Reaches b c ts = ∀ i → entries (postJournal b (journal ts)) i ≈ entries c i

  private
    next : Ledger → Transfer → Ledger
    next b t = postJournal b (asTx t ∷ [])

    silent : ∀ b t → SameReport b (next b t)
    silent (ledger f ok) (move x a b same) j
      rewrite collect-∙ q f (swapRow x a b) j | collect-swap q x a b j | same =
        sym (trans (∙-congˡ (Transfers.internal x (q b) j)) (identityʳ _))

  unchanged : ∀ b ts → SameReport b (postJournal b (journal ts))
  unchanged b [] j = refl
  unchanged b (t ∷ ts) j = trans (silent b t j) (unchanged (next b t) ts j)

  necessary : ∀ b c ts → Reaches b c ts → SameReport b c
  necessary b c ts end j = trans (unchanged b ts j)
    (collect-net q (entries (postJournal b (journal ts))) (entries c) end j)

  module Using (s : Fin k → Fin n) (covers : q ∘ s ≗ id) where
    Temporary : Fin n → Set
    Temporary i = s (q i) ≢ i

    SameTemporary : Ledger → Ledger → Set
    SameTemporary b c = ∀ i → Temporary i → entries b i ≈ entries c i

    Cleared : Ledger → Set
    Cleared b = ∀ i → Temporary i → entries b i ≈ ε

    cleared? : ∀ b → Dec (Cleared b)
    cleared? b = Fin.all? λ i → Dec.¬? (s (q i) Fin.≟ i) Dec.→? Vec.≡-dec ℕ._≟_ _ _

    -- No line is carried forward on a temporary account.
    off : ∀ f i → Temporary i → collect s f i ≡ ε
    off f i temp = collect-miss s f i λ j eq →
      temp (Eq.trans (Eq.cong s (Eq.trans (Eq.cong q (Eq.sym eq)) (covers j))) eq)

    private
      rep = s ∘ q
      reduced = fromℤᵛ ∘ toℤᵛ

      -- Do not manufacture turnover on representatives or for zero balances.
      emit : Transfer → List Transfer → List Transfer
      emit t@(move x a b _) ts with a Fin.≟ b | Vec.≡-dec ℕ._≟_ x (replicate m 0)
      ... | yes _ | _     = ts
      ... | no _  | yes _ = ts
      ... | no _  | no _  = t ∷ ts

      clear : Fin n → T → List Transfer → List Transfer
      clear a (d // c) ts = emit (move d (rep a) a eq) (emit (move c a (rep a) (Eq.sym eq)) ts)
        where eq = covers (q a)

      sweep : ∀ {l} → (Fin l → Fin n) → Vector T l → List Transfer
      sweep {ℕ.zero}  p f = []
      sweep {ℕ.suc l} p f = clear (p zero) (f zero) (sweep (tail p) (tail f))

      skipped : ∀ x a b p ts → (a ≢ b → x ≡ replicate m 0) → emit (move x a b p) ts ≡ ts
      skipped x a b p ts skip with a Fin.≟ b | Vec.≡-dec ℕ._≟_ x (replicate m 0)
      ... | yes _ | _     = Eq.refl
      ... | no _  | yes _ = Eq.refl
      ... | no ne | no nz = ⊥-elim (nz (skip ne))

      idle : ∀ a t ts → (Temporary a → t ≡ ε) → clear a t ts ≡ ts
      idle a (d // c) ts skip = Eq.trans
        (skipped d (rep a) a (covers (q a)) _ (Eq.cong debit ∘ skip))
        (skipped c a (rep a) (Eq.sym (covers (q a))) ts (λ ne → Eq.cong credit (skip (ne ∘ Eq.sym))))

      clear-cong : ∀ a t u ts → (Temporary a → t ≡ u) → clear a t ts ≡ clear a u ts
      clear-cong a t u ts eq = decide (rep a Fin.≟ a)
        where
        decide : Dec (rep a ≡ a) → clear a t ts ≡ clear a u ts
        decide (yes fixed) = Eq.trans (idle a t ts (λ ne → ⊥-elim (ne fixed)))
          (Eq.sym (idle a u ts (λ ne → ⊥-elim (ne fixed))))
        decide (no temp) = Eq.cong (λ v → clear a v ts) (eq temp)

      sweep-cong : ∀ {l} (p : Fin l → Fin n) f g → (∀ i → Temporary (p i) → f i ≡ g i) →
        sweep p f ≡ sweep p g
      sweep-cong {ℕ.zero} p f g eq = Eq.refl
      sweep-cong {ℕ.suc l} p f g eq = Eq.trans
        (clear-cong (p zero) (f zero) (g zero) _ (eq zero))
        (Eq.cong (clear (p zero) (g zero)) (sweep-cong (tail p) (tail f) (tail g) (λ i → eq (suc i))))

      sweep-empty : ∀ {l} (p : Fin l → Fin n) → sweep p (λ _ → ε) ≡ []
      sweep-empty {ℕ.zero} p = Eq.refl
      sweep-empty {ℕ.suc l} p = Eq.trans (idle (p zero) ε _ (λ _ → Eq.refl)) (sweep-empty (tail p))

      effect : List Transfer → Entries
      effect []       i = ε
      effect (t ∷ ts) i = proj₁ (asTx t) i ∙ effect ts i

      posted : ∀ b ts i → entries (postJournal b (journal ts)) i ≈ entries b i ∙ effect ts i
      posted b [] i = sym (identityʳ _)
      posted b (t ∷ ts) i = trans (posted (next b t) ts i) (assoc _ _ _)

      emit-effect : ∀ t ts i → effect (emit t ts) i ≈ proj₁ (asTx t) i ∙ effect ts i
      emit-effect (move x a b _) ts i with a Fin.≟ b | Vec.≡-dec ℕ._≟_ x (replicate m 0)
      ... | yes Eq.refl | _ = sym (trans (∙-congʳ (Transfers.internal x a i)) (identityˡ _))
      ... | no _ | yes Eq.refl = sym (trans (∙-congʳ (Transfers.zero-row a b i)) (identityˡ _))
      ... | no _ | no _ = refl

      column : ∀ {l} (a : Fin l) d c i →
        δ a (P.embed DB d) i ∙ δ a (P.embed CB c) i ≈ δ a (d // c) i
      column zero    d c zero    = sym (P.decompose d c)
      column zero    d c (suc i) = identityˡ ε
      column (suc a) d c zero    = identityˡ ε
      column (suc a) d c (suc i) = column a d c i

      exchange = comm∧assoc⇒middleFour ∙-cong comm assoc

      -- Regroup the two possible transfers by endpoint rather than by side.
      clear-effect : ∀ a t ts i → effect (clear a t ts) i ≈
        (δ a (t ⁻¹) i ∙ δ (rep a) t i) ∙ effect ts i
      clear-effect a (d // c) ts i = trans (emit-effect u (emit v ts) i)
        (trans (∙-congˡ (emit-effect v ts i))
        (trans (sym (assoc _ _ _)) (∙-congʳ pair)))
        where
        b = rep a
        u = move d b a (covers (q a))
        v = move c a b (Eq.sym (covers (q a)))
        pair : swapRow d b a i ∙ swapRow c a b i ≈ δ a (c // d) i ∙ δ b (d // c) i
        pair = trans (∙-congʳ (comm _ _))
          (trans (exchange _ _ _ _)
            (∙-cong (trans (comm _ _) (column a c d i)) (column b d c i)))

      sweep-effect : ∀ {l} (p : Fin l → Fin n) f i → effect (sweep p f) i ≈
        collect p (λ r → f r ⁻¹) i ∙ collect (rep ∘ p) f i
      sweep-effect {ℕ.zero} p f i = sym (identityˡ ε)
      sweep-effect {ℕ.suc l} p f i = trans (clear-effect (p zero) (f zero) (sweep (tail p) (tail f)) i)
        (trans (∙-congˡ (sweep-effect (tail p) (tail f) i)) (exchange _ _ _ _))

      route : Entries → List Transfer
      route f = sweep id (reduced ∘ f)

      route-effect : ∀ f i → effect (route f) i ≈ (f i ⁻¹) ∙ collect s (collect q f) i
      route-effect f i = trans (sweep-effect id (reduced ∘ f) i)
        (∙-cong
          (trans (reflexive (collect-id (λ a → reduced (f a) ⁻¹) i)) (⁻¹-cong (encode-read DB (f i))))
          (trans (collect-net rep (reduced ∘ f) f (λ a → encode-read DB (f a)) i)
            (sym (reflexive (collect-∘ q s f i)))))

    -- Closing is an actual journal. Its net result agrees with lifting the
    -- quotient, even though a lift alone would erase the closing turnover.
    closing : Ledger → List Transfer
    closing b = route (entries b)

    -- Neither turnover nor the balances on the carriers affect the list.
    closing-cong : ∀ b c → SameTemporary b c → closing b ≡ closing c
    closing-cong b c same = sweep-cong id (reduced ∘ entries b) (reduced ∘ entries c)
      (λ i temp → fromℤᵛ-cong (toℤᵛ-cong _ _ (same i temp)))

    nothing-to-close : ∀ b → Cleared b → closing b ≡ []
    nothing-to-close b zeroed = Eq.trans (sweep-cong id (reduced ∘ entries b) (λ _ → ε)
      (λ i temp → Eq.trans (fromℤᵛ-cong (λ u → Eq.trans (toℤᵛ-cong _ _ (zeroed i temp) u)
        (toℤᵛ-ε u))) fromℤᵛ-zero)) (sweep-empty id)

    adjustment : Ledger → Entries
    adjustment b = effect (closing b)

    adjustment-cong : ∀ b c → SameTemporary b c → adjustment b ≗ adjustment c
    adjustment-cong b c same i = Eq.cong (λ ts → effect ts i) (closing-cong b c same)

    offset : ∀ b i → entries b i ∙ adjustment b i ≈ collect s (collect q (entries b)) i
    offset b i = trans (∙-congˡ (route-effect (entries b) i)) (cancel _ _)

    closed : ∀ b i → entries (postJournal b (journal (closing b))) i ≈
      collect s (collect q (entries b)) i
    closed b i = trans (posted b (closing b) i) (offset b i)

    -- The cleared books are precisely the fixed points of report and lift.
    fixed : ∀ b → Cleared b ⇔ (∀ i → entries b i ≈ collect s (collect q (entries b)) i)
    fixed b = mk⇔ forward (λ same i temp → trans (same i) (reflexive (off f i temp)))
      where
      f = collect q (entries b)
      forward : Cleared b → ∀ i → entries b i ≈ collect s f i
      forward clear i with closed b i
      ... | eq rewrite nothing-to-close b clear = eq

    -- Cancel the same journal from the same closing position.
    determines : ∀ b c → SameReport b c → SameTemporary b c → ∀ i → entries b i ≈ entries c i
    determines b c same temp i = ∙-cancelʳ (adjustment b i) _ _
      (trans (offset b i) (trans positions (trans (sym (offset c i)) (∙-congˡ (sym adjustments)))))
      where
      positions = collect-net s (collect q (entries b)) (collect q (entries c)) same i
      adjustments = reflexive (adjustment-cong b c temp i)

    -- Clear just the difference. Equal balances require no entries.
    plan : Ledger → Ledger → List Transfer
    plan b c = route (λ i → entries b i ∙ (entries c i ⁻¹))

    sufficient : ∀ b c → SameReport b c → Reaches b c (plan b c)
    sufficient b c eq i = trans (posted b (plan b c) i)
      (trans (∙-congˡ (trans (route-effect diff i)
        (trans (∙-congˡ residual) (identityʳ _)))) (cancel (f i) (g i)))
      where
      f = entries b; g = entries c
      diff = λ i → f i ∙ (g i ⁻¹)
      zero-line : ∀ j → collect q diff j ≈ ε
      zero-line j rewrite collect-∙ q f (λ a → g a ⁻¹) j | collect-⁻¹ q g j = x≈y⇒x∙y⁻¹≈ε (eq j)
      residual = trans (collect-net s (collect q diff) (λ _ → ε) zero-line i) (reflexive (collect-ε s i))

    exact : ∀ b c → SameReport b c ⇔ (∃ λ ts → Reaches b c ts)
    exact b c = mk⇔ (λ eq → plan b c , sufficient b c eq) (λ { (ts , ok) → necessary b c ts ok })

    reconcile : ∀ b c → Dec (∃ λ ts → Reaches b c ts)
    reconcile b c = Dec.map (exact b c) (sameReport? b c)

    -- Which questions about balances can the smaller ledger answer?
    -- The question need not be additive. Test one internal transfer at a time.
    module Question {Answer : Set} (ask : Ledger → Answer)
      (net : ∀ b c → (∀ i → entries b i ≈ entries c i) → ask b ≡ ask c) where
      private module R = Bookkeeping m k

      Invariant : Set
      Invariant = ∀ b t → ask b ≡ ask (postJournal b (asTx t ∷ []))

      Reads : (R.Ledger → Answer) → Set
      Reads read = (∀ x y → (∀ j → R.entries x j ≈ R.entries y j) → read x ≡ read y)
                 × (∀ b → ask b ≡ read (Along.ledger q b))

      fromReport : R.Ledger → Answer
      fromReport = ask ∘ Along.ledger s

      factor : Invariant → Reads fromReport
      factor stable = (λ x y eq → net _ _ (collect-net s (R.entries x) (R.entries y) eq)) ,
        λ b → Eq.trans (steps b (closing b)) (net _ _ (closed b))
        where
        steps : ∀ b ts → ask b ≡ ask (postJournal b (journal ts))
        steps b [] = Eq.refl
        steps b (t ∷ ts) = Eq.trans (stable b t) (steps (next b t) ts)

      criterion : Invariant ⇔ (∃ Reads)
      criterion = mk⇔ (λ stable → fromReport , factor stable)
        λ { (read , respects , agrees) b t → Eq.trans (agrees b)
          (Eq.trans (respects _ _ (silent b t)) (Eq.sym (agrees (next b t)))) }

      unique : ∀ read → Reads read → read ≗ fromReport
      unique read (respects , agrees) x = Eq.trans
        (respects x (Along.ledger q (Along.ledger s x))
          (λ j → sym (reflexive (Quotient.section q s covers (R.entries x) j))))
        (Eq.sym (agrees (Along.ledger s x)))
