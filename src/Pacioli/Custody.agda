{-# OPTIONS --safe #-}

module Pacioli.Custody where

open import Data.List.Base using (List; []; _++_; length)
open import Data.List.Properties using (++-assoc; ++-identityʳ; ++-cancelʳ; length-++)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕ
import Data.Nat.Properties as ℕ
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; module ≡-Reasoning)
open import Relation.Binary.PropositionalEquality.WithK using (≡-irrelevant)
open import Pacioli.Core using (T-Account; _//_; module Pacioli)

module Custody (A : Set) where
  open ≡-Reasoning
  module P = Pacioli ℕ.+-0-commutativeMonoid ℕ.+-cancelˡ-≡

  -- Objects are outstanding words. An arrow remembers both boundary
  -- words, but forgets the interleaving of receipts and deliveries.
  record Flow (before after : List A) : Set where
    constructor flow
    field
      received delivered : List A
      fifo : before ++ received ≡ delivered ++ after

  open Flow public

  private
    variable
      u v w x y z : List A

  idle : Flow x x
  idle {x} = flow [] [] (++-identityʳ x)

  infixl 5 _then_
  _then_ : Flow x y → Flow y z → Flow x z
  _then_ {x} {y} {z} (flow a b p) (flow c d q) = flow (a ++ c) (b ++ d) (begin
    x ++ (a ++ c) ≡⟨ sym (++-assoc x a c) ⟩
    (x ++ a) ++ c ≡⟨ cong (_++ c) p ⟩
    (b ++ y) ++ c ≡⟨ ++-assoc b y c ⟩
    b ++ (y ++ c) ≡⟨ cong (b ++_) q ⟩
    b ++ (d ++ z) ≡⟨ sym (++-assoc b d z) ⟩
    (b ++ d) ++ z ∎)

  same-flow : ∀ {f g : Flow x y} → received f ≡ received g → delivered f ≡ delivered g → f ≡ g
  same-flow {f = flow a b p} {flow .a .b q} refl refl = cong (flow a b) (≡-irrelevant p q)

  idle-first : (f : Flow x y) → idle then f ≡ f
  idle-first f = same-flow refl refl

  idle-last : (f : Flow x y) → f then idle ≡ f
  idle-last f = same-flow (++-identityʳ (received f)) (++-identityʳ (delivered f))

  then-assoc : (f : Flow x y) (g : Flow y z) (h : Flow z w) →
    (f then g) then h ≡ f then (g then h)
  then-assoc f g h = same-flow (++-assoc (received f) (received g) (received h))
                              (++-assoc (delivered f) (delivered g) (delivered h))

  -- In space the shared boundary is a word crossing between stages,
  -- rather than a queue left by one step for the next.
  pipeline : (up : Flow x y) (down : Flow u v) → delivered up ≡ received down →
    Flow (u ++ x) (v ++ y)
  pipeline {x} {y} {u} {v} (flow a m p) (flow n b q) ack = flow a b (begin
    (u ++ x) ++ a ≡⟨ ++-assoc u x a ⟩
    u ++ (x ++ a) ≡⟨ cong (u ++_) p ⟩
    u ++ (m ++ y) ≡⟨ cong (λ t → u ++ (t ++ y)) ack ⟩
    u ++ (n ++ y) ≡⟨ sym (++-assoc u n y) ⟩
    (u ++ n) ++ y ≡⟨ cong (_++ y) q ⟩
    (b ++ v) ++ y ≡⟨ ++-assoc b v y ⟩
    b ++ (v ++ y) ∎)

  -- Divide a pipeline by its first stage. If the opening and closing
  -- inventories split and the intakes agree, the missing stage is FIFO.
  residual : (up : Flow x y) (whole : Flow (u ++ x) (v ++ y)) →
    received up ≡ received whole → Flow u v
  residual {x} {y} {u} {v} (flow a m p) (flow c b q) eq =
    flow m b (++-cancelʳ y _ _ (begin
      (u ++ m) ++ y ≡⟨ ++-assoc u m y ⟩
      u ++ (m ++ y) ≡⟨ cong (u ++_) (sym p) ⟩
      u ++ (x ++ a) ≡⟨ sym (++-assoc u x a) ⟩
      (u ++ x) ++ a ≡⟨ cong ((u ++ x) ++_) eq ⟩
      (u ++ x) ++ c ≡⟨ q ⟩
      b ++ (v ++ y) ≡⟨ sym (++-assoc b v y) ⟩
      (b ++ v) ++ y ∎))

  pipeline-residual : (up : Flow x y) (whole : Flow (u ++ x) (v ++ y)) (eq : received up ≡ received whole) →
    pipeline up (residual {u = u} {v = v} up whole eq) refl ≡ whole
  pipeline-residual up whole eq = same-flow eq refl

  residual-pipeline : (up : Flow x y) (down : Flow u v) (eq : delivered up ≡ received down) →
    residual up (pipeline up down eq) refl ≡ down
  residual-pipeline up down eq = same-flow eq refl

  pipeline-idle : ∀ x u → pipeline (idle {x}) (idle {u}) refl ≡ idle
  pipeline-idle x u = same-flow refl refl

  interchange : (f : Flow x y) (g : Flow y z) (h : Flow u v) (k : Flow v w)
    (p : delivered f ≡ received h) (q : delivered g ≡ received k) →
    pipeline (f then g) (h then k) (cong₂ _++_ p q) ≡ pipeline f h p then pipeline g k q
  interchange f g h k p q = same-flow refl refl

  post : Flow x y → T-Account ℕ
  post f = length (received f) // length (delivered f)

  balance : (f : Flow x y) → post f P.≈ᵀ (length y // length x)
  balance {x} {y} (flow a b p) = begin
    length a ℕ.+ length x ≡⟨ ℕ.+-comm (length a) (length x) ⟩
    length x ℕ.+ length a ≡⟨ sym (length-++ x) ⟩
    length (x ++ a)       ≡⟨ cong length p ⟩
    length (b ++ y)       ≡⟨ length-++ b ⟩
    length b ℕ.+ length y ≡⟨ ℕ.+-comm (length b) (length y) ⟩
    length y ℕ.+ length b ∎

  post-idle : ∀ x → post (idle {x}) ≡ P.εᵀ
  post-idle x = refl

  post-then : (f : Flow x y) (g : Flow y z) → post (f then g) ≡ post f P.∙ᵀ post g
  post-then f g = cong₂ _//_ (length-++ (received f)) (length-++ (delivered f))

  -- Temporal composition preserves gross amounts. Consolidation cancels
  -- internal turnover, so only the group elements need agree.
  post-pipeline : (up : Flow x y) (down : Flow u v) (ack : delivered up ≡ received down) →
    (post up P.∙ᵀ post down) P.≈ᵀ post (pipeline up down ack)
  post-pipeline (flow a m _) (flow .m b _) refl =
    ℕ.+-assoc (length a) (length m) (length b)
