{-# OPTIONS --safe #-}

module Pacioli.Signal where

open import Data.Bool.Base using (Bool; true; false; not; _∨_; _∧_; if_then_else_)
open import Data.Bool.Properties using (∨-identityʳ)
open import Data.List.Base using (List; []; _∷_; null)
open import Data.Nat.Base using (_≤′_; ≤′-refl; ≤′-step; s≤s; z≤n)
open import Data.Product.Base using (_×_; _,_; ∃; uncurry′)
open import Function.Bundles using (_⇔_; mk⇔; Equivalence; _↪_; mk↪)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Pacioli.Custody
open import Pacioli.Settlement

module Signal (A : Set) where
  open Custody A
  open Settlement A

  private variable x y z u v : List A

  -- Did we open empty? Did we deliver anything?
  bits : Flow x y → Bool × Bool
  bits {x} f = null x , not (null (delivered f))

  light : Flow x y → Bool
  light f = uncurry′ _∨_ (bits f)

  shifts stages : Bool × Bool → Bool × Bool → Bool × Bool
  shifts (e , a) (_ , b) = e , a ∨ b
  stages (u , _) (d , b) = d ∧ u , b

  bits-then : (f : Flow x y) (g : Flow y z) → bits (f then g) ≡ shifts (bits f) (bits g)
  bits-then (flow _ [] _) g = refl
  bits-then (flow _ (_ ∷ _) _) g = refl

  bits-pipeline : (up : Flow x y) (down : Flow u v) (ack : delivered up ≡ received down) →
    bits (pipeline up down ack) ≡ stages (bits up) (bits down)
  bits-pipeline {u = []} up down refl = refl
  bits-pipeline {u = _ ∷ _} up down refl = refl

  light-idle : ∀ x → light (idle {x}) ≡ null x
  light-idle x = ∨-identityʳ (null x)

  -- If we opened in debt and delivered nothing, FIFO forces the next
  -- shift to open in debt too. This is why OR works on its own in time.
  light-then : (f : Flow x y) (g : Flow y z) → light (f then g) ≡ light f ∨ light g
  light-then {[]} f g = refl
  light-then {_ ∷ _} (flow _ (_ ∷ _) _) g = refl
  light-then {_ ∷ _} (flow _ [] refl) g = refl

  Recurs : Run → Set
  Recurs r = ∀ i → ∃ λ j → i ≤′ j × light (tick r j) ≡ true

  private
    served : (f : Flow x y) → light f ≡ true → AtLeast 1 x → AtLeast 1 (delivered f)
    served {_ ∷ _} (flow _ [] _) () _
    served {_ ∷ _} (flow _ (_ ∷ _) _) _ _ = s≤s z≤n

    lit : (f : Flow x y) → x ⊑ delivered f → light f ≡ true
    lit {[]} f _ = refl
    lit {_ ∷ _} (flow _ _ _) (suffix _ refl) = refl

    -- A zero-length window can only be lit at an empty cut. In that
    -- case the actual tick starting there is lit as well.
    find : ∀ r {i j} (p : i ≤′ j) → light (window r p) ≡ true →
      ∃ λ k → i ≤′ k × light (tick r k) ≡ true
    find r {i} ≤′-refl on rewrite light-idle (held r i) =
      i , ≤′-refl , cong (_∨ not (null (delivered (tick r i)))) on
    find r (≤′-step {j} p) on rewrite light-then (window r p) (tick r j)
      with light (window r p) in earlier
    ... | true = find r p earlier
    ... | false = j , p , on

  recurrence : ∀ r → Settles r ⇔ Recurs r
  recurrence r = mk⇔ forward (λ often → settlement {r} (backward often))
    where
    forward : Settles r → Recurs r
    forward paid i with paid i
    ... | j , p , done = find r p (lit (window r p) done)

    backward : Recurs r → Responsive r
    backward often i due with often i
    ... | j , p , on = opportunity r p due (served (tick r j) on)

  -- A finite test for a shift repeated forever, even if it ends full.
  repeat : Flow x x → Run
  repeat {x} f = run (λ _ → x) (λ _ → f)

  cycle : (f : Flow x x) → Settles (repeat f) ⇔ light f ≡ true
  cycle f = mk⇔ (λ paid → let _ , _ , on = R.to paid 0 in on)
                (λ on → R.from λ i → i , ≤′-refl , on)
    where module R = Equivalence (recurrence (repeat f))

  pipeline-recurrence : ∀ up down (ack : ∀ i → delivered (tick up i) ≡ received (tick down i)) →
    Recurs (Pipeline.both up down ack) ⇔ (Recurs up × Recurs down)
  pipeline-recurrence up down ack = mk⇔
    (λ often → let paid = Both.from often in U.to (upstream paid) , D.to (downstream paid))
    (λ { (send , forward) → Both.to (compose (U.from send) (D.from forward)) })
    where
    open Pipeline up down ack
    module U = Equivalence (recurrence up)
    module D = Equivalence (recurrence down)
    module Both = Equivalence (recurrence both)

  -- A uniform local report sufficient to compute just the outside light
  -- of any two matching stages must distinguish at least four values.
  four-values : ∀ {s} {S : Set s} → A → (report : ∀ {x y} → Flow x y → S) →
    (outside : S → S → Bool) →
    (∀ {x y u v} (up : Flow x y) (down : Flow u v) (ack : delivered up ≡ received down) →
      outside (report up) (report down) ≡ light (pipeline up down ack)) →
    (Bool × Bool) ↪ S
  four-values {S = S} a report outside correct =
    mk↪ {to = encode} {from = decode} λ { {p} refl → recover p }
    where
    one = a ∷ []
    send : Flow one []
    send = flow [] one refl
    hold : Flow [] one
    hold = flow one [] refl
    pass : Flow [] []
    pass = flow one one refl
    fill : Flow one (a ∷ one)
    fill = flow one [] refl
    replace : Flow one one
    replace = flow one one refl

    -- All four receive the same word, so the same sender can probe them.
    encode : Bool × Bool → S
    encode (true  , false) = report hold
    encode (true  , true)  = report pass
    encode (false , false) = report fill
    encode (false , true)  = report replace

    -- Prepend a sender in debt to expose delivery. Then append an empty
    -- receiver which holds that delivery to expose the opening balance.
    decode : S → Bool × Bool
    decode s = outside s (if paid then report hold else report (idle {[]})) , paid
      where paid = outside (report send) s

    recover : ∀ p → decode (encode p) ≡ p
    recover (true  , false) rewrite correct send hold refl    | correct hold (idle {[]}) refl = refl
    recover (true  , true)  rewrite correct send pass refl    | correct pass hold refl = refl
    recover (false , false) rewrite correct send fill refl    | correct fill (idle {[]}) refl = refl
    recover (false , true)  rewrite correct send replace refl | correct replace hold refl = refl
