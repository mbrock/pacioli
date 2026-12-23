{-# OPTIONS --safe #-}

module Pacioli.Controls where

open import Algebra.Bundles using (AbelianGroup)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F; 4F)
open import Data.Fin.Properties using (_≟_; all?; injective⇒≤)
open import Data.Nat.Base using (ℕ; _+_; _≤_)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
import Data.Vec.Base as V
open import Data.Vec.Functional using ([]; _∷_)
open import Function.Base using (_∘_)
open import Function.Bundles using (Equivalence)
open import Relation.Binary.PropositionalEquality.Core as Eq using (_≡_; _≢_; refl; cong)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no; ¬?; _×?_; _⊎?_; _→?_; toWitness)
open import Relation.Nullary.Negation.Core using (¬_)

open import Pacioli.Accounting using (module Accounting)
open import Pacioli.Core using (_//_)
open import Pacioli.Financial using (module Financial)
open import Pacioli.Incidence using (module Incidence)
open import Pacioli.Ledger using (module Bookkeeping)
open import Pacioli.Reconciliation using (module Reconciliation)
open import Pacioli.Redundancy using (module Redundancy; module Three; module Four)
open import Pacioli.Reporting using (module Reporting)
open import Pacioli.Transfers using (module Transfers)

-- Keep the two familiar financial statements. How many lines must
-- their control sheets have? One commodity suffices for lower bounds.
module Controls where
  open Financial using (Role; toSheet; toIncome)
  open Financial.Roles
  open Financial.Closing using (carry; covers)
  open Bookkeeping 1 5 using (Ledger; ledger; entries)
  open Incidence 1 using (_≃_; blank)
  open Reporting 1
  private
    variable k l : ℕ
    module A = Accounting 1 5
    module G = AbelianGroup A.P.abelianGroup
    unit = 1 V.∷ V.[]
    empty = ledger blank (A.total-ε 5)

  Together : (Role → Fin k) → (Role → Fin l) → Set
  Together p q = ∀ b c → Reconciliation.SameReport 1 p b c → Reconciliation.SameReport 1 q b c →
    entries b ≃ entries c

  Backup : (Role → Fin k) → Set
  Backup u = Together toSheet u × Together toIncome u

  -- A shared identification would hide even an elementary transfer.
  private
    separate : ∀ (p : Role → Fin k) (q : Role → Fin l) → Together p q →
      ∀ i j → p i ≡ p j → q i ≡ q j → i ≡ j
    separate p q read i j ep eq with i ≟ j
    ... | yes e = e
    ... | no ne = ⊥-elim (absurd (Transfers.external unit i j ne
      (read b empty (silent p ep) (silent q eq) i)))
      where
      absurd : unit ≢ V.replicate 1 0
      absurd ()
      b = ledger (A.swapRow unit i j) (A.swapBalanced unit i j)
      silent : ∀ {h} (v : Role → Fin h) → v i ≡ v j → Reconciliation.SameReport 1 v b empty
      silent v same z = G.trans (G.reflexive (collect-swap v unit i j z))
        (G.trans (Eq.subst (λ a → Accounting.swapRow 1 _ unit a (v j) z G.≈ G.ε)
          (Eq.sym same) (Transfers.internal unit (v j) z)) (G.sym (G.reflexive (collect-ε v z))))

    Distinct : Fin k → Fin k → Fin k → Set
    Distinct a b c = a ≢ b × a ≢ c × b ≢ c

    distinct? : ∀ (a b c : Fin 3) → Dec (Distinct a b c)
    distinct? a b c = ¬? (a ≟ b) ×? ¬? (a ≟ c) ×? ¬? (b ≟ c)

    -- Both triples must use all three lines, with capital in common.
    match : ∀ (a l k r x : Fin 3) → Distinct a l k → Distinct r x k →
      (a ≡ r × l ≡ x) ⊎ (a ≡ x × l ≡ r)
    match = toWitness {a? = all? λ a → all? λ l → all? λ k → all? λ r → all? λ x →
      distinct? a l k →? distinct? r x k →? (((a ≟ r) ×? (l ≟ x)) ⊎? ((a ≟ x) ×? (l ≟ r)))} tt

  triples : ∀ (u : Role → Fin k) → Backup u →
    Distinct (u asset) (u liability) (u capital) × Distinct (u revenue) (u expense) (u capital)
  triples u (sheet , income) =
    (apart toIncome income asset liability refl (λ ()) , apart toIncome income asset capital refl (λ ()) ,
      apart toIncome income liability capital refl (λ ())) ,
    apart toSheet sheet revenue expense refl (λ ()) , apart toSheet sheet revenue capital refl (λ ()) ,
      apart toSheet sheet expense capital refl (λ ())
    where
    apart : ∀ (p : Role → Fin 3) → Together p u → ∀ i j → p i ≡ p j → i ≢ j → u i ≢ u j
    apart p read i j eq ne = ne ∘ separate p u read i j eq

  at-least-three : ∀ (u : Role → Fin k) → Backup u → 3 ≤ k
  at-least-three u backup = injective⇒≤ {f = u ∘ carry}
    λ {i} {j} eq → carry-injective i j (separate toIncome u (proj₂ backup) (carry i) (carry j)
      (Eq.trans (pool i) (Eq.sym (pool j))) eq)
    where
    pool : ∀ i → toIncome (carry i) ≡ 0F
    pool 0F = refl
    pool 1F = refl
    pool 2F = refl
    carry-injective : ∀ i j → carry i ≡ carry j → i ≡ j
    carry-injective i j eq = Eq.trans (Eq.sym (covers i)) (Eq.trans (cong toSheet eq) (covers j))

  -- Debit assets and liabilities, credit revenue and expenses. Every
  -- minimal backup misses this same nonzero movement, in either pairing.
  movement : Ledger
  movement = ledger (d ∷ d ∷ G.ε ∷ c ∷ c ∷ []) refl
    where d = unit // V.replicate 1 0; c = V.replicate 1 0 // unit

  straight crossed : Role → Fin 3
  straight = 0F ∷ 1F ∷ 2F ∷ 0F ∷ 1F ∷ []
  crossed  = 0F ∷ 1F ∷ 2F ∷ 1F ∷ 0F ∷ []

  pairings : ∀ (u : Role → Fin 3) → Backup u →
    (u asset ≡ u revenue × u liability ≡ u expense) ⊎ (u asset ≡ u expense × u liability ≡ u revenue)
  pairings u ok = match _ _ _ _ _ (proj₁ (triples u ok)) (proj₂ (triples u ok))

  private
    quiet : ∀ (u p : Role → Fin 3) → (∀ i → u i ≡ u (carry (p i))) →
      collect p (entries movement) ≃ blank → Reconciliation.SameReport 1 u movement empty
    quiet u p eq zero j = G.trans (G.reflexive (collect-map eq (entries movement) j))
      (G.trans (G.sym (G.reflexive (collect-∘ p (u ∘ carry) (entries movement) j)))
        (G.trans (collect-net (u ∘ carry) (collect p (entries movement)) blank zero j)
          (G.trans (G.reflexive (collect-ε (u ∘ carry) j)) (G.sym (G.reflexive (collect-ε u j))))))

  blind : ∀ (u : Role → Fin 3) → Backup u → Reconciliation.SameReport 1 u movement empty
  blind u ok = both (pairings u ok)
    where
    both : (u asset ≡ u revenue × u liability ≡ u expense) ⊎
      (u asset ≡ u expense × u liability ≡ u revenue) → Reconciliation.SameReport 1 u movement empty
    both (inj₁ (ar , lx)) = quiet u straight
      (λ { 0F → refl ; 1F → refl ; 2F → refl ; 3F → Eq.sym ar ; 4F → Eq.sym lx })
      (λ { 0F → refl ; 1F → refl ; 2F → refl })
    both (inj₂ (ax , lr)) = quiet u crossed
      (λ { 0F → refl ; 1F → refl ; 2F → refl ; 3F → Eq.sym lr ; 4F → Eq.sym ax })
      (λ { 0F → refl ; 1F → refl ; 2F → refl })

  -- The third sheet can detect, but no choice of a single additional
  -- sheet can correct. The two hypotheses can leave just position intact.
  module OneExtra {k : ℕ} (u : Role → Fin k) where
    w : Fin 3 → ℕ
    w = 3 ∷ 3 ∷ k ∷ []
    q : ∀ i → Role → Fin (w i)
    q 0F = toSheet
    q 1F = toIncome
    q 2F = u
    module Code = Redundancy w q 1
    module Test = Three w q 1

    faithful : Code.Faithful
    faithful b c all = Financial.Closing.Income.Balances.together 1
      (proj₂ Financial.Closing.shape) b c (all 0F) (all 1F)

    required : Code.One.Detects → Backup u
    required ok = Test.necessary faithful ok 0F 2F (λ ()) , Test.necessary faithful ok 1F 2F (λ ())

    minimum : Code.One.Detects → 3 ≤ k
    minimum ok = at-least-three u (required ok)

    insufficient : ¬ Code.One.Corrects
    insufficient ok = clash (separate toSheet toSheet read capital revenue refl refl)
      where
      clash : _≢_ {A = Role} capital revenue; clash ()
      read : Together toSheet toSheet
      read b c l _ = Equivalence.to Code.One.correction ok 1F 2F b c
        λ { 0F _ _ → l ; 1F ne _ → ⊥-elim (ne refl) ; 2F _ ne → ⊥-elim (ne refl) }

  module Minimal (u : Role → Fin 3) where
    open OneExtra u

    -- Even a particular alarm cannot eliminate a single suspect.
    any-blame : Code.One.Detects → ∀ x s → ∃ λ b → Code.One.Fits s b x
    any-blame ok = Test.every-suspect (λ i j _ → Eq.cong₂ _+_ (width i) (width j))
      (Equivalence.to (Test.exact faithful unit (λ ())) ok)
      where
      width : ∀ i → w i ≡ 3
      width 0F = refl
      width 1F = refl
      width 2F = refl

  module TwoExtra {k l : ℕ} (u : Role → Fin k) (v : Role → Fin l) where
    w : Fin 4 → ℕ
    w = 3 ∷ 3 ∷ k ∷ l ∷ []
    q : ∀ i → Role → Fin (w i)
    q 0F = toSheet
    q 1F = toIncome
    q 2F = u
    q 3F = v
    module Code = Redundancy w q 1
    module Test = Four w q 1

    minimum : Code.One.Corrects → 7 ≤ k + l
    minimum ok = bound u v a b (Test.necessary ok 2F 3F (λ ()))
      where
      a : Backup u
      a = Test.necessary ok 0F 2F (λ ()) , Test.necessary ok 1F 2F (λ ())
      b : Backup v
      b = Test.necessary ok 0F 3F (λ ()) , Test.necessary ok 1F 3F (λ ())
      bound : ∀ {i j} (p : Role → Fin i) (r : Role → Fin j) → Backup p → Backup r →
        Together p r → 7 ≤ i + j
      bound {i} {j} p r x y both with 3 ℕ.≟ i | 3 ℕ.≟ j
      ... | no ne | _ = ℕ.+-mono-≤ (ℕ.≤∧≢⇒< (at-least-three p x) ne) (at-least-three r y)
      ... | yes _ | no ne = ℕ.+-mono-≤ (at-least-three p x) (ℕ.≤∧≢⇒< (at-least-three r y) ne)
      ... | yes refl | yes refl = ⊥-elim (changed (both movement empty (blind p x) (blind r y) asset))
        where changed : ¬ (entries movement asset G.≈ entries empty asset); changed ()

  -- Both bounds are attained. Split liabilities from expenses on the
  -- straight check so that the common invisible movement is exposed.
  split : Role → Fin 4
  split = 0F ∷ 1F ∷ 2F ∷ 0F ∷ 3F ∷ []

  module Alarm = OneExtra crossed
  module Repair = TwoExtra crossed split

  three-lines : Alarm.Code.One.Detects
  three-lines = Alarm.Test.detects (toWitness {a? = Alarm.Code.anyTwo?} tt)

  seven-lines : Repair.Code.One.Corrects
  seven-lines = Repair.Test.corrects (toWitness {a? = Repair.Code.anyTwo?} tt)

  -- The extra line pays for keeping *both* conventional statements.
  -- Keep position but replace income, and four triples can correct.
  module WithoutIncome where
    q : Fin 4 → Role → Fin 3
    q 0F = toSheet
    q 1F = straight
    q 2F = 0F ∷ 1F ∷ 0F ∷ 1F ∷ 2F ∷ []
    q 3F = 0F ∷ 1F ∷ 1F ∷ 2F ∷ 0F ∷ []

    module Code = Redundancy (λ _ → 3) q 1
    corrects : Code.One.Corrects
    corrects = Four.corrects (λ _ → 3) q 1 (toWitness {a? = Code.anyTwo?} tt)
