{-# OPTIONS --safe #-}

module Pacioli.Journal where

open import Agda.Builtin.FromString public using (fromString)
open import Agda.Builtin.FromString using (IsString)
open import Agda.Builtin.String using (primStringEquality)
open import Data.Bool.Base using (Bool; true; false; T; not; _∧_)
open import Data.Bool.ListAction using (any)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Integer.Base as Int using (ℤ)
import Data.Integer.Show as Int
open import Data.List.Base public using ([]; _∷_; _++_)
-- A do-block builds a list in source order, for both postings and entries.
open import Data.List.Base public using () renaming (_∷_ to _>>_; [] to end)
open import Data.List.Base as List using (List; length; map; lookup)
open import Data.Maybe.Base using (Maybe; just; nothing; is-just)
open import Data.Nat.Base using (ℕ; _≡ᵇ_)
import Data.Nat.Show as Nat
open import Data.Product.Base using (_,_; proj₁)
open import Data.String.Base as Str using (String; padLeft; padRight)
import Data.String.Literals as Literals
open import Data.Unit.Base public using (tt)
import Data.Vec.Base as Vec
open import Function.Bundles using (_⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary.Decidable.Core using (True; toWitness)

open import Pacioli.Core public using (Orientation; DB; CB; T-Account; _//_)
open import Pacioli.Core using (debit; credit)
open import Pacioli.Accounting using (module Accounting)
open import Pacioli.Ledger using (module Bookkeeping)
open import Pacioli.Reporting using (module Reporting)
open import Pacioli.Solvency using (module Liquidity)
open import Pacioli.Vectors using (module NonNegativeVectors)

record Account : Set where
  constructor account
  field
    name : String
    normal : Orientation

private
  distinct : List String → Bool
  distinct [] = true
  distinct (x ∷ xs) = not (any (primStringEquality x) xs) ∧ distinct xs

  found : ∀ {A : Set} (x : Maybe A) → T (is-just x) → A
  found (just x) _ = x
  found nothing ()

-- A literal resolves to a position in this particular chart. Unknown names
-- fail during type checking, before a posting can be constructed.
record Name {A : Set} (label : A → String) (names : List A) : Set where
  constructor named
  field index : Fin (length names)
open Name using (index)

instance
  text : IsString String
  text = Literals.isString

  reference : ∀ {A} {label : A → String} {names} → IsString (Name label names)
  reference {label = label} {names} = record
    { Constraint = λ s → T (is-just (find s))
    ; fromString = λ s {{ok}} → named (found (find s) ok) }
    where find = λ s → List.findIndexᵇ (λ x → primStringEquality s (label x)) names

UniqueAccounts : List Account → Set
UniqueAccounts accounts = T (distinct (map Account.name accounts))

record Chart : Set where
  constructor chart
  field
    accounts : List Account
    units : List String
    {{uniqueAccounts}} : UniqueAccounts accounts
    {{uniqueUnits}} : T (distinct units)

module Books (book : Chart) where
  open Chart book

  private
    m = length units
    n = length accounts
    module A = Accounting m n
    module B = Bookkeeping m n

  AccountName Commodity : Set
  AccountName = Name Account.name accounts
  Commodity = Name (λ s → s) units

  record Posting : Set where
    constructor line
    field
      side : Orientation
      who : AccountName
      quantity : ℕ
      unit : Commodity

  dr cr : AccountName → ℕ → Commodity → Posting
  dr = line DB
  cr = line CB

  oneUnit : Commodity → ℕ → A.Amount
  oneUnit u = NonNegativeVectors.single m (index u)

  row : List Posting → B.Entries
  row [] i = A.P.εᵀ
  row (line p a q u ∷ rest) i =
    A.δ (index a) (A.P.embed p (oneUnit u q)) i A.P.∙ᵀ row rest i

  record Entry : Set where
    constructor checked
    field
      date description : String
      postings : List Posting
      balanced : A.Balanced (row postings)

  -- Keep the offending entry's date and description visible in type errors.
  BalancedEntry : String → String → List Posting → Set
  BalancedEntry _ _ ps = True (B.trialBalance? (row ps))

  transaction : (date description : String) → (ps : List Posting) →
    {{ok : BalancedEntry date description ps}} → Entry
  transaction date description ps {{ok}} = checked date description ps
    (toWitness {a? = B.trialBalance? (row ps)} ok)

  Journal : Set
  Journal = List Entry

  asTx : Entry → A.Tx
  asTx (checked _ _ ps ok) = row ps , ok

  close : Journal → B.Ledger
  close journal = B.postJournal (B.ledger (λ _ → A.P.εᵀ) (A.total-ε n)) (map asTx journal)

  close-++ : ∀ js ks → close (js ++ ks) ≡ B.postJournal (close js) (map asTx ks)
  close-++ = go (close [])
    where
    go : ∀ b js ks → B.postJournal b (map asTx (js ++ ks)) ≡
      B.postJournal (B.postJournal b (map asTx js)) (map asTx ks)
    go b [] ks = refl
    go b (e ∷ es) ks = go (B.postJournal b (asTx e ∷ [])) es ks

  -- Post a period from zero to measure its movements. Adding them to the
  -- opening book recovers the closing book, down to both gross columns.
  close-sum : ∀ js ks i → B.entries (close (js ++ ks)) i ≡
    B.entries (close js) i A.P.∙ᵀ B.entries (close ks) i
  close-sum js ks i rewrite close-++ js ks =
    go (close js) (close []) (sym (Gross.identityʳ x)) (map asTx ks)
    where
    module Gross = Reporting.Gross m
    x = B.entries (close js) i
    go : ∀ b c → B.entries b i ≡ x A.P.∙ᵀ B.entries c i → ∀ ts →
      B.entries (B.postJournal b ts) i ≡ x A.P.∙ᵀ B.entries (B.postJournal c ts) i
    go b c eq [] = eq
    go b c eq (t ∷ ts) = go (B.postJournal b (t ∷ [])) (B.postJournal c (t ∷ []))
      (trans (cong (A.P._∙ᵀ proj₁ t i) eq) (Gross.assoc x (B.entries c i) (proj₁ t i))) ts

  private
    normal : Fin n → Orientation
    normal i = Account.normal (lookup accounts i)

    module Iso = B.R.ToℤᵛGroup.IsGroupIsomorphism
    reading = λ i → B.R.reading-iso (normal i)

    readRow : B.Entries → Fin n → Fin m → ℤ
    readRow = B.decode normal

    movement : AccountName → Commodity → Entry → ℤ
    movement a u e = readRow (row (Entry.postings e)) (index a) (index u)

  balance : Journal → AccountName → Commodity → ℤ
  balance journal a u = readRow (B.entries (close journal)) (index a) (index u)

  balance-empty : ∀ a u → balance [] a u ≡ Int.0ℤ
  balance-empty (named i) (named j) = Iso.ε-homo (reading i) j

  balance-sum : ∀ js ks a u → balance (js ++ ks) a u ≡ balance js a u Int.+ balance ks a u
  balance-sum js ks (named i) (named j) = trans
    (cong (λ t → B.R.readVector (normal i) t j) (close-sum js ks i))
    (Iso.∙-homo (reading i) (B.entries (close js) i) (B.entries (close ks) i) j)

  SameBalances : Journal → Journal → Set
  SameBalances js ks = ∀ a u → balance js a u ≡ balance ks a u

  same-balances : ∀ js ks → (∀ i → B.entries (close js) i A.P.≈ᵀ B.entries (close ks) i) ⇔
    SameBalances js ks
  same-balances js ks = mk⇔
    (λ { eq (named i) (named j) → Iso.⟦⟧-cong (reading i) {xs i} {ys i} (eq i) j })
    (λ eq i → Iso.injective (reading i) (λ j → eq (named i) (named j)))
    where
    xs = B.entries (close js)
    ys = B.entries (close ks)

  -- Gross debits and credits, regardless of normal side.
  turnover : Journal → AccountName → Commodity → T-Account ℕ
  turnover journal a u = Vec.lookup (debit t) (index u) // Vec.lookup (credit t) (index u)
    where t = B.entries (close journal) (index a)

  -- Extra stock needed before the first entry to avoid an overdraft.
  minimumOpening : Journal → AccountName → Commodity → ℕ
  minimumOpening journal a u = Liquidity.opening (map (movement a u) journal)

  balances : Journal → Commodity → List String
  balances journal u = List.tabulate λ i →
    padRight ' ' 24 (Account.name (lookup accounts i)) Str.++ " " Str.++
    padLeft ' ' 9 (Int.show (readRow entries i (index u))) Str.++ " " Str.++ lookup units (index u)
    where entries = B.entries (close journal)

  daybook : Journal → List String
  daybook = List.concatMap showEntry
    where
    side : Orientation → String
    side DB = "dr"
    side CB = "cr"

    showLine : Posting → String
    showLine (line p a x u) = "  " Str.++ side p Str.++ "  " Str.++
      padRight ' ' 24 (Account.name (lookup accounts (index a))) Str.++ " " Str.++
      padLeft ' ' 9 (Nat.show x) Str.++ " " Str.++ lookup units (index u)

    showEntry : Entry → List String
    showEntry (checked date memo ps _) = (date Str.++ "  " Str.++ memo) ∷ map showLine ps

  -- One line per transaction touching this account and commodity, even if
  -- its postings net to zero. The last column is the running balance.
  register : Journal → AccountName → Commodity → List String
  register journal a u = go Int.0ℤ journal
    where
    touches : Posting → Bool
    touches (line _ b _ v) =
      (toℕ (index a) ≡ᵇ toℕ (index b)) ∧ (toℕ (index u) ≡ᵇ toℕ (index v))

    go : ℤ → Journal → List String
    go running [] = []
    go running (e@(checked date memo ps _) ∷ rest) with any touches ps
    ... | false = go running rest
    ... | true = (date Str.++ "  " Str.++ padRight ' ' 32 memo Str.++ " " Str.++
      padLeft ' ' 9 (Int.show change) Str.++ " " Str.++ padLeft ' ' 9 (Int.show next) Str.++
      " " Str.++ lookup units (index u)) ∷ go next rest
      where
      change = movement a u e
      next = running Int.+ change
