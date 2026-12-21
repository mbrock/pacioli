{-# OPTIONS --safe #-}

module Pacioli.LinearBuffer where

open import Data.List.Base using (List; []; _∷_; _++_; length; take; drop)
open import Data.List.Properties using (++-identityʳ; length-++; length-++-≤ˡ; length-drop; take++drop≡id; drop-drop)
open import Data.Nat.Base using (ℕ; suc; _+_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕ
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)
open import Pacioli.Custody

module LinearBuffer (A : Set) (capacity : ℕ) where
  open Custody A

  -- Only the initialised prefix is stored. Its length is the end cursor.
  record Buffer : Set where
    constructor buffer
    field
      storage : List A
      seek : ℕ
      valid : seek ≤ length storage
      bounded : length storage ≤ capacity

  open Buffer public

  empty : Buffer
  empty = buffer [] 0 z≤n z≤n

  unread : Buffer → List A
  unread b = drop (seek b) (storage b)

  Fits : Buffer → List A → Set
  Fits b xs = length (storage b) + length xs ≤ capacity

  append : (b : Buffer) (xs : List A) → Fits b xs → Buffer
  append (buffer s i ok _) xs room = buffer (s ++ xs) i
    (ℕ.≤-trans ok (length-++-≤ˡ s {xs}))
    (ℕ.≤-trans (ℕ.≤-reflexive (length-++ s {xs})) room)

  private
    drop-append : ∀ i (s xs : List A) → i ≤ length s → drop i (s ++ xs) ≡ drop i s ++ xs
    drop-append 0 s xs _ = refl
    drop-append (suc i) (_ ∷ s) xs (s≤s ok) = drop-append i s xs ok

  receipt : ∀ b xs room → Flow (unread b) (unread (append b xs room))
  receipt b xs room = flow xs [] (sym (drop-append (seek b) (storage b) xs (valid b)))

  consume : (b : Buffer) (n : ℕ) → seek b + n ≤ length (storage b) → Buffer
  consume b n ok = buffer (storage b) (seek b + n) ok (bounded b)

  delivery : ∀ b n ok → Flow (unread b) (unread (consume b n ok))
  delivery b n ok = flow [] (take n (unread b))
    (trans (++-identityʳ (unread b)) (trans (sym (take++drop≡id n (unread b)))
      (cong (take n (unread b) ++_) (drop-drop (seek b) n (storage b)))))

  rebase : Buffer → Buffer
  rebase b = buffer (unread b) 0 z≤n (ℕ.≤-trans
    (ℕ.≤-reflexive (length-drop (seek b) (storage b)))
    (ℕ.≤-trans (ℕ.m∸n≤m _ (seek b)) (bounded b)))

  closing : ∀ b → Flow (unread b) (unread (rebase b))
  closing b = idle

  reclaimed : ∀ b → seek b + length (storage (rebase b)) ≡ length (storage b)
  reclaimed b = trans (cong (seek b +_) (length-drop (seek b) (storage b)))
                      (ℕ.m+[n∸m]≡n (valid b))

  -- Match the whole buffer between steps. Matching only unread words
  -- would let a trace silently borrow the space of a compacted buffer.
  data Path (start : Buffer) : Buffer → Set where
    stay : Path start start
    put : ∀ {b} → Path start b → ∀ xs (room : Fits b xs) → Path start (append b xs room)
    get : ∀ {b} → Path start b → ∀ n (ok : seek b + n ≤ length (storage b)) → Path start (consume b n ok)
    compact : ∀ {b} → Path start b → Path start (rebase b)

  observe : ∀ {a b} → Path a b → Flow (unread a) (unread b)
  observe stay = idle
  observe (put {b} p xs room) = observe p then receipt b xs room
  observe (get {b} p n ok) = observe p then delivery b n ok
  observe (compact {b} p) = observe p then closing b

  join : ∀ {a b c} → Path a b → Path b c → Path a c
  join p stay = p
  join p (put q xs room) = put (join p q) xs room
  join p (get q n ok) = get (join p q) n ok
  join p (compact q) = compact (join p q)

  observe-join : ∀ {a b c} (p : Path a b) (q : Path b c) →
    observe (join p q) ≡ observe p then observe q
  observe-join p stay = sym (idle-last (observe p))
  observe-join p (put {b} q xs room) rewrite observe-join p q =
    then-assoc (observe p) (observe q) (receipt b xs room)
  observe-join p (get {b} q n ok) rewrite observe-join p q =
    then-assoc (observe p) (observe q) (delivery b n ok)
  observe-join p (compact {b} q) rewrite observe-join p q =
    then-assoc (observe p) (observe q) (closing b)

module FourSlots where
  open import Data.Char.Base using (Char)
  open import Data.String.Base using (toList)
  open import Relation.Nullary.Negation.Core using (¬_)
  open import Pacioli.Core using (_//_)
  open LinearBuffer Char 4
  open Custody Char

  full = append empty (toList "abcd") ℕ.≤-refl
  read-two = consume full 2 (s≤s (s≤s z≤n))

  no-room : ¬ Fits read-two (toList "EF")
  no-room (s≤s (s≤s (s≤s (s≤s ()))))

  first : Path empty read-two
  first = get (put stay (toList "abcd") ℕ.≤-refl) 2 (s≤s (s≤s z≤n))

  upstream : Flow [] (toList "cdEF")
  upstream = observe (put (compact first) (toList "EF") ℕ.≤-refl)

  downstream : Flow [] (toList "b")
  downstream = observe (get (put (stay {start = empty}) (toList "ab") (s≤s (s≤s z≤n))) 1 (s≤s z≤n))

  combined : Flow [] (toList "bcdEF")
  combined = pipeline upstream downstream refl

  outside : post combined ≡ (6 // 1)
  outside = refl

  turnover : (post upstream P.∙ᵀ post downstream) ≡ (8 // 3)
  turnover = refl
