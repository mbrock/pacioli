{-# OPTIONS --safe #-}

module Pacioli.Retry where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _++_; length; drop)
open import Data.List.Properties using (++-cancelʳ; drop-drop)
open import Data.Nat.Base using (ℕ; suc; _≤_; s≤s)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (∃; _×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; module ≡-Reasoning)
open import Pacioli.Custody
open import Pacioli.Handoff
open import Pacioli.LinearBuffer
open import Pacioli.Odometer
open import Pacioli.Settlement
open import Pacioli.WriteLoop

-- Compare two executions on the same budgets for *new* bytes. Only the
-- second can lose replies. There is no further input during this flush.
module Retry {A : Set} {N : ℕ} (input : LinearBuffer.Buffer A N) (tag : Odometer.Tag N)
  (budget : ℕ → ℕ) (reply : ℕ → Bool) where
  open Custody A
  open Handoff A N
  open LinearBuffer A N
  open Settlement A
  open ≡-Reasoning
  module Ideal = WriteLoop input budget

  private
    respond : Link → Bool → Link
    respond x b = if b then release x else x

    attempt : ∀ x n b → Shift x (respond (commit x n) b)
    attempt x n false = send x n
    attempt x n true  = send x n ∙ ack (commit x n)

    no-input : ∀ x n b → received (payload (attempt x n b)) ≡ []
    no-input x n false = refl
    no-input x n true  = refl

    same-debt : ∀ x b → owed (respond x b) ≡ owed x
    same-debt x false = refl
    same-debt x true  = unchanged x

  state : ℕ → Link
  state 0 = start input tag
  state (suc i) = respond (commit (state i) (budget i)) (reply i)

  work : ∀ i → Shift (state i) (state (suc i))
  work i = attempt (state i) (budget i) (reply i)

  open Schedule state work public

  -- The sender's clock only advances on a fresh reply. A reply on call
  -- i includes the work of that call, even when it accepted zero bytes.
  last : ℕ → ℕ
  last 0 = 0
  last (suc i) = if reply i then suc i else last i

  unpaid : ∀ j → owed (state j) ≡ drop (Ideal.offered j) (unread input)
  unpaid 0 = initial input tag
  unpaid (suc i) = begin
    owed (state (suc i))                                    ≡⟨ same-debt (commit (state i) (budget i)) (reply i) ⟩
    owed (commit (state i) (budget i))                      ≡⟨ remaining (state i) (budget i) ⟩
    drop (budget i) (owed (state i))                        ≡⟨ cong (drop (budget i)) (unpaid i) ⟩
    drop (budget i) (drop (Ideal.offered i) (unread input)) ≡⟨ drop-drop (Ideal.offered i) (budget i) (unread input) ⟩
    drop (Ideal.offered (suc i)) (unread input)             ∎

  kept : ∀ j → retained (state j) ≡ drop (Ideal.offered (last j)) (unread input)
  kept 0 = refl
  kept (suc i) = check (reply i) (unpaid (suc i))
    where
    next = commit (state i) (budget i)
    check : ∀ b → owed (respond next b) ≡ drop (Ideal.offered (suc i)) (unread input) →
      retained (respond next b) ≡ drop (Ideal.offered (if b then suc i else last i)) (unread input)
    check false _ = kept i
    check true eq = trans (sym (initial (source (release next)) (current next))) eq

  -- A closed FIFO with the ideal remainder on clock k must have made
  -- precisely the ideal deliveries on that clock, letter for letter.
  module Reading (r : Run) (k : ℕ → ℕ) (closed : ∀ i → Closed r i)
    (opening : held r 0 ≡ unread input)
    (tracks : ∀ j → held r j ≡ drop (Ideal.offered (k j)) (unread input)) where

    sent : ℕ → List A
    sent j = delivered (window r (ℕ.z≤′n {j}))

    checkpoint : ∀ j → unread input ≡ sent j ++ held r j
    checkpoint j = trans (sym opening) (remainder r (closed 0) (ℕ.z≤′n {j}))

    private
      rest : ∀ j → held r j ≡ unread (Ideal.state (k j))
      rest j = trans (tracks j) (sym (Ideal.remaining (k j)))

    matches : ∀ j → sent j ≡ Ideal.sent (k j)
    matches j = ++-cancelʳ (held r j) _ _ (begin
      sent j ++ held r j                             ≡⟨ sym (checkpoint j) ⟩
      unread input                                   ≡⟨ Ideal.checkpoint (k j) ⟩
      Ideal.sent (k j) ++ unread (Ideal.state (k j)) ≡⟨ cong (Ideal.sent (k j) ++_) (sym (rest j)) ⟩
      Ideal.sent (k j) ++ held r j                   ∎)

    covered : ∀ j → (length (unread input) ≤ Ideal.offered (k j)) ⇔ (held r j ≡ [])
    covered j = mk⇔
      (λ enough → trans (rest j) (Equivalence.to (Ideal.covered (k j)) enough))
      (λ clear → Equivalence.from (Ideal.covered (k j)) (trans (sym (rest j)) clear))

    coverage : Settles r ⇔ (∃ λ j → length (unread input) ≤ Ideal.offered (k j))
    coverage = mk⇔
      (λ ok → let j , _ , _ , clear = drain {r} ok 0 (closed 0) in j , Equivalence.from (covered j) clear)
      (λ { (j , enough) → drained r j (closed j) (Equivalence.to (covered j) enough) })

  private
    closed : ∀ i → Closed writes i
    closed _ {j} _ = no-input (state j) (budget j) (reply j)

  module Sink = Reading writes (λ i → i) closed (initial input tag) unpaid
  module Sender = Reading Queue.both last closed (stock 0) (λ j → trans (stock j) (kept j))

  -- The word between the two readings is exactly what a receipt buys.
  lag : ∀ j → Sink.sent j ≡ Sender.sent j ++ pending (state j)
  lag j = begin
    Sink.sent j                             ≡⟨ sym (cong (_++ Sink.sent j) clear) ⟩
    pending (state 0) ++ Sink.sent j        ≡⟨ cong (pending (state 0) ++_) (Queue.handoff p) ⟩
    pending (state 0) ++ received f         ≡⟨ fifo f ⟩
    delivered f ++ pending (state j)        ≡⟨ cong (λ g → delivered g ++ pending (state j)) (Queue.consolidate p) ⟩
    Sender.sent j ++ pending (state j)      ∎
    where
    p = ℕ.z≤′n {j}
    f = window replies p
    clear : pending (state 0) ≡ []
    clear rewrite Odometer.same N tag = refl

module FinalReply where
  open import Data.Char.Base using (Char)
  open import Data.Fin.Patterns using (0F)
  open import Data.String.Base using (toList)
  open import Relation.Nullary.Negation.Core using (¬_)
  open Handoff Char 4
  open Settlement Char

  budget : ℕ → ℕ
  budget 0 = 2
  budget 1 = 2
  budget _ = 0

  first first-and-third : ℕ → Bool
  first 0 = true
  first _ = false
  first-and-third 2 = true
  first-and-third i = first i

  module Lost = Retry FourSlots.full 0F budget first
  module Found = Retry FourSlots.full 0F budget first-and-third

  arrived-once : Settles Lost.writes
  arrived-once = Equivalence.from Lost.Sink.coverage (2 , ℕ.≤-refl)

  -- The first receipt came too early. There will never be another.
  short : ∀ j → ¬ (4 ≤ Lost.Ideal.offered (Lost.last j))
  short 0 ()
  short 1 (s≤s (s≤s ()))
  short (suc (suc i)) = short (suc i)

  stuck : ¬ Settles Lost.Queue.both
  stuck ok = let j , enough = Equivalence.to Lost.Sender.coverage ok in short j enough

  -- No new capacity at the sink. One more receipt frees the sender.
  before : Found.Sink.sent 2 ≡ toList "abcd" × Found.Sender.sent 2 ≡ toList "ab"
    × retained (Found.state 2) ≡ toList "cd"
  before = refl , refl , refl

  after : Found.Sink.sent 3 ≡ toList "abcd" × Found.Sender.sent 3 ≡ toList "abcd"
    × retained (Found.state 3) ≡ []
  after = refl , refl , refl

  free : Settles Found.Queue.both
  free = Equivalence.from Found.Sender.coverage (3 , ℕ.≤-refl)
