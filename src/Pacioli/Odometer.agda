{-# OPTIONS --safe #-}

module Pacioli.Odometer where

open import Data.Bool.Base using (Bool; false; true)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base as Fin using (Fin; toℕ)
import Data.Fin.Properties as Fin
open import Data.List.Base using (List; _++_; length; take; drop; replicate)
open import Data.List.Properties using (++-cancelʳ; length-take; length-replicate; take++drop≡id)
open import Data.Nat.Base using (ℕ; suc; _+_; _∸_; _*_; _≤_; _<_; s≤s)
open import Data.Nat.DivMod using (_%_; _mod_; _/_; m%n<n; m≤n⇒m%n≡m; %-distribˡ-+;
  m%n%n≡m%n; n%n≡0; m≡m%n+[m/n]*n)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (_,_)
open import Function.Definitions using (Injective)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; sym; trans; module ≡-Reasoning)

-- A fresh reading of a cumulative counter. At most N items can have
-- crossed the boundary since the last reading we acknowledged.
module Odometer (N : ℕ) where
  private M = suc N

  Tag = Fin M

  stamp : ℕ → Tag
  stamp i = i mod M

  advance : Tag → ℕ → Tag
  advance t n = stamp (toℕ t + n)

  distance : Tag → Tag → ℕ
  distance t u = ((M ∸ toℕ t) + toℕ u) % M

  private
    value : ∀ i → toℕ (stamp i) ≡ i % M
    value i = Fin.toℕ-fromℕ< (m%n<n i M)

    left : ∀ a b → (a % M + b) % M ≡ (a + b) % M
    left a b = trans (%-distribˡ-+ (a % M) b M)
      (trans (cong (λ i → (i + b % M) % M) (m%n%n≡m%n a M)) (sym (%-distribˡ-+ a b M)))

    right : ∀ a b → (a + b % M) % M ≡ (a + b) % M
    right a b rewrite ℕ.+-comm a (b % M) | left b a | ℕ.+-comm b a = refl

  same : ∀ t → distance t t ≡ 0
  same t = trans (cong (_% M) (ℕ.m∸n+n≡m (Fin.toℕ≤n t))) (n%n≡0 M)

  step : ∀ t u n → distance t u + n ≤ N → distance t (advance u n) ≡ distance t u + n
  step t u n fits = begin
    distance t (advance u n)   ≡⟨ cong (λ j → (a + j) % M) (value (toℕ u + n)) ⟩
    (a + (toℕ u + n) % M) % M ≡⟨ right a (toℕ u + n) ⟩
    (a + (toℕ u + n)) % M     ≡⟨ cong (_% M) (sym (ℕ.+-assoc a (toℕ u) n)) ⟩
    (a + toℕ u + n) % M       ≡⟨ sym (left (a + toℕ u) n) ⟩
    (distance t u + n) % M    ≡⟨ m≤n⇒m%n≡m fits ⟩
    distance t u + n          ∎
    where open ≡-Reasoning; a = M ∸ toℕ t

  count : ∀ b n → advance (stamp b) n ≡ stamp (b + n)
  count b n = Fin.toℕ-injective (trans (value (toℕ (stamp b) + n))
    (trans (cong (λ i → (i + n) % M) (value b)) (trans (left b n) (sym (value (b + n))))))

  read : ∀ b n → n ≤ N → distance (stamp b) (stamp (b + n)) ≡ n
  read b n fits rewrite sym (count b n) = trans (step t t n bound) (cong (_+ n) (same t))
    where
    t = stamp b
    bound : distance t t + n ≤ N
    bound rewrite same t = fits

  -- Even give the recovery program the full old offset b and the entire
  -- offer. It may construct any word, provided it finishes the job once.
  Exact : ∀ {A R : Set} → (ℕ → R) → (ℕ → R → List A → List A) → Set
  Exact mark resume = ∀ b xs n → n ≤ length xs → length xs ≤ N →
    take n xs ++ resume b (mark (b + n)) xs ≡ xs

  retry : ∀ {A : Set} → ℕ → Tag → List A → List A
  retry b t = drop (distance (stamp b) t)

  exact : ∀ {A : Set} → Exact stamp (retry {A})
  exact b xs n le fits rewrite read b n (ℕ.≤-trans le fits) = take++drop≡id n xs

  module Necessary {A R : Set} (a : A) (mark : ℕ → R) (resume : ℕ → R → List A → List A)
    (works : Exact mark resume) where

    -- A single all-equal offer forces distinct receipts for all N + 1 cuts.
    separates : ∀ b {i j} → i ≤ N → j ≤ N → mark (b + i) ≡ mark (b + j) → i ≡ j
    separates b {i} {j} p q eq = trans (sym (size i p)) (trans (cong length prefixes) (size j q))
      where
      xs = replicate N a
      len = length-replicate N {x = a}
      fits = ℕ.≤-reflexive len
      size : ∀ k → k ≤ N → length (take k xs) ≡ k
      size k le = trans (length-take k xs) (ℕ.m≤n⇒m⊓n≡m (ℕ.≤-trans le (ℕ.≤-reflexive (sym len))))
      prefixes : take i xs ≡ take j xs
      prefixes = ++-cancelʳ (resume b (mark (b + j)) xs) _ _ (trans
        (cong (λ r → take i xs ++ resume b r xs) (sym eq)) (trans
          (works b xs i (ℕ.≤-trans p (ℕ.≤-reflexive (sym len))) fits)
          (sym (works b xs j (ℕ.≤-trans q (ℕ.≤-reflexive (sym len))) fits))))

    window : ∀ b → Injective _≡_ _≡_ (λ (i : Tag) → mark (b + toℕ i))
    window b {i} {j} eq = Fin.toℕ-injective (separates b (Fin.toℕ≤pred[n] i) (Fin.toℕ≤pred[n] j) eq)

  minimum : ∀ {A : Set} {k} → A → (mark : ℕ → Fin k) (resume : ℕ → Fin k → List A → List A) →
    Exact mark resume → M ≤ k
  minimum a mark resume ok = Fin.injective⇒≤ (Necessary.window a mark resume ok 0)

  module Tight {A : Set} (a : A) (mark : ℕ → Tag) (resume : ℕ → Tag → List A → List A)
    (works : Exact mark resume) where
    open Necessary a mark resume works

    -- The next mark must repeat one of the current M. All but the
    -- oldest are still in the next window, where repetition is forbidden.
    period : ∀ b → mark (b + M) ≡ mark b
    period b with Fin.pigeonhole (ℕ.n<1+n M) (λ { Fin.zero → mark (b + M)
                                                ; (Fin.suc i) → mark (b + toℕ i) })
    ... | Fin.zero , Fin.suc Fin.zero , _ , eq = trans eq (cong mark (ℕ.+-identityʳ b))
    ... | Fin.zero , Fin.suc (Fin.suc i) , _ , eq = ⊥-elim (ℕ.<-irrefl (sym clash) (Fin.toℕ<n i))
      where
      clash : N ≡ toℕ i
      clash = separates (suc b) ℕ.≤-refl (Fin.toℕ≤n i) (trans (cong mark (sym (ℕ.+-suc b N)))
        (trans eq (cong mark (ℕ.+-suc b (toℕ i)))))
    ... | Fin.suc i , Fin.suc j , lt , eq = ⊥-elim (Fin.<-irrefl (cong Fin.suc (window b eq)) lt)

    -- Thus every minimal position-only scheme is this counter up to
    -- renaming its digits. No update law on mark was assumed.
    relabel : ∀ n → mark n ≡ mark (toℕ (stamp n))
    relabel n = trans (cong mark (m≡m%n+[m/n]*n n M))
      (trans (laps (n % M) (n / M)) (cong mark (sym (value n))))
      where
      laps : ∀ b k → mark (b + k * M) ≡ mark b
      laps b 0 = cong mark (ℕ.+-identityʳ b)
      laps b (suc k) = trans (cong mark (sym (ℕ.+-assoc b M (k * M))))
        (trans (laps (b + M) k) (period b))

-- Allowing arbitrarily old replies changes even a one-place protocol.
-- Accept a fresh step, ignore every reading at or behind our position.
module Stale {R : Set} (mark : ℕ → R) (accept : ℕ → R → Bool)
  (fresh : ∀ b → accept b (mark (suc b)) ≡ true)
  (old : ∀ b i → i ≤ b → accept b (mark i) ≡ false) where

  private
    apart : ∀ {i j} → i < j → mark i ≢ mark j
    apart {i} {suc b} (s≤s le) eq with trans (sym (old b i le))
      (trans (cong (accept b) eq) (fresh b))
    ... | ()

  unbounded : Injective _≡_ _≡_ mark
  unbounded eq = ℕ.≤-antisym (ℕ.≮⇒≥ λ lt → apart lt (sym eq)) (ℕ.≮⇒≥ λ lt → apart lt eq)
