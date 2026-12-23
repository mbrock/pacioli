{-# OPTIONS --safe #-}

module Pacioli.Handoff where

open import Data.List.Base using (List; []; _∷_; _++_; length; take; drop)
open import Data.List.Properties using (++-identityʳ; ++-identityʳ-unique; length-++-≤ˡ;
  take++drop≡id; length-take; length-drop; drop-drop)
open import Data.Nat.Base using (ℕ; suc; _+_; _≤_; z≤n)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (_×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)
open import Pacioli.Custody
open import Pacioli.LinearBuffer
open import Pacioli.Odometer
open import Pacioli.Settlement

module Handoff (A : Set) (N : ℕ) where
  open LinearBuffer A N
  open Custody A
  open Odometer N
  open Settlement A

  -- The sender holds the buffer and its last confirmed tag. The sink
  -- holds the current tag. Advancing the sink need not advance the sender.
  record Link : Set where
    constructor link
    field
      source : Buffer
      confirmed current : Tag
      within : distance confirmed current ≤ length (unread source)

    retained = unread source
    gap = distance confirmed current
    pending = take gap retained
    owed = drop gap retained

    split : pending ++ owed ≡ retained
    split = take++drop≡id gap retained

    slots : gap + length owed ≡ length retained
    slots = trans (cong (gap +_) (length-drop gap retained)) (ℕ.m+[n∸m]≡n within)

    outstanding : length pending ≡ gap
    outstanding = trans (length-take gap retained) (ℕ.m≤n⇒m⊓n≡m within)

    limit : length retained ≤ N
    limit = bounded (rebase source)

    owed-limit : length owed ≤ N
    owed-limit = ℕ.≤-trans (ℕ.m≤n+m _ gap) (ℕ.≤-trans (ℕ.≤-reflexive slots) limit)

    pending-limit : length pending ≤ N
    pending-limit = ℕ.≤-trans (ℕ.≤-reflexive outstanding) (ℕ.≤-trans within limit)

  open Link public
  private variable x y z : Link

  -- One concrete buffer path, plus the word that actually reached the
  -- sink. They share intake. Buffer consumption means *release* here.
  record Shift (x y : Link) : Set where
    constructor shift
    field
      path : Path (source x) (source y)
      arrived : List A
      once : owed x ++ received (observe path) ≡ arrived ++ owed y

    payload : Flow (owed x) (owed y)
    payload = flow (received (observe path)) arrived once

    sender : Flow (pending x ++ owed x) (pending y ++ owed y)
    sender = flow (received f) (delivered f) (trans (cong (_++ received f) (split x))
      (trans (fifo f) (cong (delivered f ++_) (sym (split y)))))
      where f = observe path

    -- The second FIFO follows by cancellation. Its arrivals are actual
    -- writes; its departures are the bytes we have authority to release.
    receipts : Flow (pending x) (pending y)
    receipts = residual payload sender refl

    -- Inspect the closing gap and count new arrivals at the sink. This
    -- decides if the sender released everything pending at the opening.
    witnessed : (pending x ⊑ delivered (observe path)) ⇔ gap y ≤ length arrived
    witnessed rewrite sym (outstanding y) = turnover receipts

    reconciled : pending x ≡ [] → (arrived ≡ delivered (observe path)) ⇔ (pending y ≡ [])
    reconciled clear = mk⇔
      (λ same → ++-identityʳ-unique _ (trans (sym same) eq))
      (λ empty′ → trans eq (trans (cong (delivered sender ++_) empty′) (++-identityʳ _)))
      where
      eq : arrived ≡ delivered sender ++ pending y
      eq = trans (cong (_++ arrived) (sym clear)) (fifo receipts)

  open Shift public

  infixl 5 _∙_
  _∙_ : Shift x y → Shift y z → Shift x z
  p ∙ q = shift (join (path p) (path q)) (arrived p ++ arrived q)
    (trans (cong (λ f → _ ++ received f) (observe-join (path p) (path q))) (fifo (payload p then payload q)))

  receipts-join : (p : Shift x y) (q : Shift y z) → receipts (p ∙ q) ≡ receipts p then receipts q
  receipts-join p q = same-flow refl (cong delivered (observe-join (path p) (path q)))

  start : Buffer → Tag → Link
  start b t = link b t t (ℕ.≤-trans (ℕ.≤-reflexive (same t)) z≤n)

  initial : ∀ b t → owed (start b t) ≡ unread b
  initial b t = cong (λ n → drop n (unread b)) (same t)

  -- On a retry the sender offers *all* retained bytes with its old tag.
  -- The sink skips the overlap before spending any of its fresh budget.
  accept : Link → ℕ → List A
  accept x n = take n (owed x)

  private
    fits : ∀ x n → gap x + length (accept x n) ≤ length (retained x)
    fits x n = ℕ.≤-trans (ℕ.+-monoʳ-≤ (gap x) (ℕ.≤-trans
      (ℕ.≤-reflexive (length-take n (owed x))) (ℕ.m⊓n≤n n _)))
      (ℕ.≤-reflexive (slots x))

    advanced : ∀ x n → distance (confirmed x) (advance (current x) (length (accept x n)))
      ≡ gap x + length (accept x n)
    advanced x n = step (confirmed x) (current x) (length (accept x n)) (ℕ.≤-trans (fits x n) (limit x))

    skip : ∀ n (xs : List A) → drop (length (take n xs)) xs ≡ drop n xs
    skip 0 _ = refl
    skip (suc n) [] = refl
    skip (suc n) (_ ∷ xs) = skip n xs

  commit : Link → ℕ → Link
  commit x n = link (source x) (confirmed x) (advance (current x) (length (accept x n)))
    (ℕ.≤-trans (ℕ.≤-reflexive (advanced x n)) (fits x n))

  remaining : ∀ x n → owed (commit x n) ≡ drop n (owed x)
  remaining x n = trans (cong (λ i → drop i (retained x)) (advanced x n))
    (trans (sym (drop-drop (gap x) (length (accept x n)) (retained x))) (skip n (owed x)))

  -- If the reply is lost, stop here. There is no rollback.
  send : ∀ x n → Shift x (commit x n)
  send x n = shift stay (accept x n) (trans (++-identityʳ (owed x))
    (trans (sym (take++drop≡id n (owed x))) (cong (accept x n ++_) (sym (remaining x n)))))

  -- A fresh cumulative receipt can arrive even on a call accepting zero.
  private
    safe : ∀ x → seek (source x) + gap x ≤ length (storage (source x))
    safe x = ℕ.≤-trans (ℕ.+-monoʳ-≤ _ (within x)) (ℕ.≤-reflexive (reclaimed (source x)))

  release : Link → Link
  release x = start (consume (source x) (gap x) (safe x)) (current x)

  released : ∀ x → retained (release x) ≡ owed x
  released x = sym (drop-drop (seek (source x)) (gap x) (storage (source x)))

  unchanged : ∀ x → owed (release x) ≡ owed x
  unchanged x = trans (initial (source (release x)) (current x)) (released x)

  ack : ∀ x → Shift x (release x)
  ack x = shift (get stay (gap x) (safe x)) [] (trans (++-identityʳ (owed x)) (sym (unchanged x)))

  -- These operations need no call to the sink, even with a reply outstanding.
  move : Link → Link
  move x = link (rebase (source x)) (confirmed x) (current x) (within x)

  pack : ∀ x → Shift x (move x)
  pack x = shift (compact stay) [] (++-identityʳ (owed x))

  load : ∀ x xs → Fits (source x) xs → Link
  load x xs room = link (append (source x) xs room) (confirmed x) (current x)
    (ℕ.≤-trans (within x) (ℕ.≤-trans (length-++-≤ˡ (retained x) {xs})
      (ℕ.≤-reflexive (cong length (fifo (receipt (source x) xs room))))))

  fill : ∀ x xs room → Shift x (load x xs room)
  fill x xs room = shift (put stay xs room) [] (trans (sym (drop-append (gap x) (retained x) xs (within x)))
    (cong (drop (gap x)) (fifo (receipt (source x) xs room))))

  -- The price of a missing receipt, in slots, even after compaction.
  pinned : ∀ x → length (storage (source (move x))) ≡ gap x + length (storage (source (move (release x))))
  pinned x = sym (trans (cong (λ xs → gap x + length xs) (released x)) (slots x))

  module Schedule (state : ℕ → Link) (work : ∀ i → Shift (state i) (state (suc i))) where
    writes replies : Run
    writes = run (λ i → owed (state i)) (λ i → payload (work i))
    replies = run (λ i → pending (state i)) (λ i → receipts (work i))
    module Queue = Pipeline writes replies (λ _ → refl)

    -- One physical queue. The two stages are delivery and confirmation.
    stock : ∀ i → held Queue.both i ≡ retained (state i)
    stock i = split (state i)

    tick-sender : ∀ i → tick Queue.both i ≡ sender (work i)
    tick-sender i = same-flow refl refl

    settlement-law : Settles Queue.both ⇔ (Settles writes × Settles replies)
    settlement-law = mk⇔ (λ ok → Queue.upstream ok , Queue.downstream ok)
      (λ { (a , b) → Queue.compose a b })

    -- In a busy stream the capacity bound itself forces receipts.
    -- N more bytes through the sink pay each of today's two slips.
    busy : (∀ i → EventuallyDelivers writes i (AtLeast N)) → Settles Queue.both
    busy traffic = Queue.compose sends confirms
      where
      sends : Settles writes
      sends i with traffic i
      ... | j , p , enough = j , p , pays (window writes p) (ℕ.≤-trans (owed-limit (state i)) enough)

      confirms : Settles replies
      confirms i with traffic i
      ... | j , p , enough = j , p , Equivalence.from (turnover (window replies p))
        (ℕ.≤-trans (pending-limit (state j)) (subst (AtLeast N) (Queue.handoff p) enough))

module LostReply where
  open import Data.Char.Base using (Char)
  open import Data.Fin.Patterns using (0F; 1F; 2F)
  open import Data.String.Base using (toList)
  open import Relation.Nullary.Negation.Core using (¬_)
  open Handoff Char 4
  open LinearBuffer Char 4
  open Custody Char

  opening = start FourSlots.full 0F
  failed = commit opening 2

  two-witnesses : retained failed ≡ toList "abcd" × pending failed ≡ toList "ab" × owed failed ≡ toList "cd"
  two-witnesses = refl , refl , refl

  -- A fresh receipt for ab lets us compact cd and load EF.
  next = move (release failed)
  loaded = load next (toList "EF") ℕ.≤-refl
  wrapped = commit loaded 3
  paid = commit wrapped 8

  retries : Shift opening paid
  retries = send opening 2 ∙ ack failed ∙ pack (release failed) ∙ fill next (toList "EF") ℕ.≤-refl
    ∙ send loaded 3 ∙ send wrapped 8

  -- The last two replies went missing. Retrying cdEF at tag zero
  -- commits just F. Even after compaction the sender cannot reuse a slot.
  skip-three : confirmed wrapped ≡ 2F × current wrapped ≡ 0F × accept wrapped 8 ≡ toList "F"
  skip-three = refl , refl , refl

  complete : arrived retries ≡ toList "abcdEF" × owed paid ≡ [] × current paid ≡ 1F
  complete = refl , refl , refl

  blocked : ¬ Fits (source (move paid)) (toList "G")
  blocked = ℕ.1+n≰n

  closed = retries ∙ ack paid

  agree : arrived closed ≡ delivered (observe (path closed))
  agree = Equivalence.from (reconciled closed refl) refl
