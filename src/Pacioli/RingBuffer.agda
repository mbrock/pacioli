{-# OPTIONS --safe #-}

module Pacioli.RingBuffer where

open import Algebra.Bundles using (AbelianGroup)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; cong; cong₂)
  renaming (refl to ≡-refl; sym to ≡-sym; trans to ≡-trans)
import Data.Nat.Base as ℕ
open import Data.Nat.Base using (ℕ)
import Data.Nat.Properties as ℕ
open import Data.Parity.Base using (0ℙ; 1ℙ)

open import Pacioli.Core
open import Pacioli.Reduction

module RingBuffer (N : ℕ) where

  record State : Set where
    constructor ring
    field
      head : ℕ
      tail : ℕ

  open State public

  -- Freestanding specification: occupancy is head - tail and free space
  -- is (tail + N) - head. Safety is exactly the two halfspace guards.
  Occupancy : State → ℕ
  Occupancy s = head s ℕ.∸ tail s

  Free : State → ℕ
  Free s = (tail s ℕ.+ N) ℕ.∸ head s

  NoUnderflow : State → Set
  NoUnderflow s = tail s ℕ.≤ head s

  NoOverflow : State → Set
  NoOverflow s = head s ℕ.≤ tail s ℕ.+ N

  HasRoom : State → Set
  HasRoom s = head s ℕ.< tail s ℕ.+ N

  HasItem : State → Set
  HasItem s = tail s ℕ.< head s

  record Safe (s : State) : Set where
    constructor safe
    field
      noUnderflow : NoUnderflow s
      noOverflow  : NoOverflow s

  open Safe public

  emptyState : State
  emptyState = ring 0 0

  enqueue : (s : State) → HasRoom s → State
  enqueue s _ = ring (ℕ.suc (head s)) (tail s)

  dequeue : (s : State) → HasItem s → State
  dequeue s _ = ring (head s) (ℕ.suc (tail s))

  emptySafe : Safe emptyState
  emptySafe = safe ℕ.z≤n ℕ.z≤n

  enqueueSafe : ∀ s → Safe s → (room : HasRoom s) → Safe (enqueue s room)
  enqueueSafe s ok room = safe
    (ℕ.m≤n⇒m≤1+n (noUnderflow ok))
    room

  dequeueSafe : ∀ s → Safe s → (item : HasItem s) → Safe (dequeue s item)
  dequeueSafe s ok item = safe
    item
    (ℕ.m≤n⇒m≤1+n (noOverflow ok))

  module P = Pacioli ℕ.+-0-commutativeMonoid ℕ.+-cancelˡ-≡
  open AbelianGroup P.abelianGroup
    renaming (Carrier to T; _≈_ to _≈ᵀ_; _∙_ to _∙ᵀ_; ε to εᵀ; _⁻¹ to _⁻¹ᵀ)

  account : State → T
  account s = head s // tail s

  capacityAccount : State → T
  capacityAccount s = head s // (tail s ℕ.+ N)

  module R = ReducedPacioli ℕ-MeetDifferenceMonoid

  reducedAccount : State → T
  reducedAccount s = R.reduce (account s)

  reducedAccountPreserves : ∀ s → reducedAccount s ≈ᵀ account s
  reducedAccountPreserves s = R.reduce-preserves (account s)

  reducedAccountDisjoint : ∀ s → (debit (reducedAccount s) ℕ.⊓ credit (reducedAccount s)) ≡ 0
  reducedAccountDisjoint s = R.reduced-disjoint (account s)

  occupancyReading : State → ℕ
  occupancyReading s = R.polarizedReading 0ℙ (account s)

  freeReading : State → ℕ
  freeReading s = R.polarizedReading 1ℙ (capacityAccount s)

  Occupancy≡reading : ∀ s → Occupancy s ≡ occupancyReading s
  Occupancy≡reading s = ≡-sym (ℕ-∸-⊓ (head s) (tail s))

  Free≡reading : ∀ s → Free s ≡ freeReading s
  Free≡reading s = ≡-sym (ℕ-∸-⊓ (tail s ℕ.+ N) (head s))

  enqueuePosting : T
  enqueuePosting = 1 // 0

  dequeuePosting : T
  dequeuePosting = 0 // 1

  accountEmpty : account emptyState ≈ᵀ εᵀ
  accountEmpty = ≡-refl

  private
    +-oneʳ : ∀ n → n ℕ.+ 1 ≡ ℕ.suc n
    +-oneʳ n = ≡-trans (ℕ.+-suc n 0) (cong ℕ.suc (ℕ.+-identityʳ n))

  enqueuePosts : ∀ s room → account (enqueue s room) ≈ᵀ account s ∙ᵀ enqueuePosting
  enqueuePosts s _ =
    let h = head s
        t = tail s
    in ≡-trans
      (cong (λ x → ℕ.suc h ℕ.+ x) (ℕ.+-identityʳ t))
      (cong (λ x → x ℕ.+ t) (≡-sym (+-oneʳ h)))

  dequeuePosts : ∀ s item → account (dequeue s item) ≈ᵀ account s ∙ᵀ dequeuePosting
  dequeuePosts s _ =
    let h = head s
        t = tail s
    in ≡-trans
      (cong (λ x → h ℕ.+ x) (+-oneʳ t))
      (cong (λ x → x ℕ.+ ℕ.suc t) (≡-sym (ℕ.+-identityʳ h)))

  readingBalanceSheet : ∀ s → Safe s → occupancyReading s ℕ.+ freeReading s ≡ N
  readingBalanceSheet s ok = ≡-trans
    (cong₂ ℕ._+_ (≡-sym (Occupancy≡reading s)) (≡-sym (Free≡reading s)))
    rawBalance
    where
    rawBalance : Occupancy s ℕ.+ Free s ≡ N
    rawBalance =
      let h = head s
          t = tail s
          o = Occupancy s
          o≤N = ℕ.m≤n+o⇒m∸n≤o h t (noOverflow ok)
          t+o≡h = ≡-trans (ℕ.+-comm t o) (ℕ.m∸n+n≡m (noUnderflow ok))
          free≡N∸o = ≡-trans
            (cong (λ x → (t ℕ.+ N) ℕ.∸ x) (≡-sym t+o≡h))
            (ℕ.[m+n]∸[m+o]≡n∸o t N o)
      in ≡-trans
        (cong (λ x → o ℕ.+ x) free≡N∸o)
        (ℕ.m+[n∸m]≡n o≤N)

  balanceSheet : ∀ s → Safe s → Occupancy s ℕ.+ Free s ≡ N
  balanceSheet s ok = ≡-trans
    (cong₂ ℕ._+_ (Occupancy≡reading s) (Free≡reading s))
    (readingBalanceSheet s ok)

  record Verified : Set where
    constructor verified
    field
      state : State
      proof : Safe state

  open Verified public

  empty : Verified
  empty = verified emptyState emptySafe

  enqueueᵛ : (b : Verified) → HasRoom (state b) → Verified
  enqueueᵛ b room = verified (enqueue (state b) room)
                             (enqueueSafe (state b) (proof b) room)

  dequeueᵛ : (b : Verified) → HasItem (state b) → Verified
  dequeueᵛ b item = verified (dequeue (state b) item)
                             (dequeueSafe (state b) (proof b) item)
