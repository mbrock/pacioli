{-# OPTIONS --safe #-}

module Pacioli.Settlement where

open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Properties using (++-monoid; ++-assoc; ++-identityʳ; ++-cancelˡ;
  ++-conicalˡ; ++-conicalʳ; ∷-injective; length-++; length-++-≤ˡ; length-++-≤ʳ)
open import Data.Nat.Base using (ℕ; suc; _⊔_; _≤_; _<_; z≤n; s≤s; _≤′_; ≤′-refl; ≤′-step)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (∃; _×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Bundles using (_⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans)
open import Relation.Nullary.Negation.Core using (contradiction)
open import Pacioli.Custody

module Settlement (A : Set) where
  open Custody A
  -- A prefix proof exhibits the suffix: xs ++ suffix ≡ ys.
  open import Algebra.Properties.Monoid.Divisibility (++-monoid A) public
    using () renaming (_∣ˡ_ to _⊑_; _,_ to suffix)
  open import Algebra.Properties.Monoid.Divisibility (++-monoid A)
    using (∣ˡ-preorder) renaming (x∣ˡy⇒zx∣ˡzy to prepend)

  cancel-prefix : ∀ (a : List A) {x y} → (a ++ x) ⊑ (a ++ y) → x ⊑ y
  cancel-prefix a {x} {y} (suffix rest eq) = suffix rest
    (++-cancelˡ a (x ++ rest) y (trans (sym (++-assoc a x rest)) eq))

  record Run : Set where
    constructor run
    field
      held : ℕ → List A
      tick : ∀ i → Flow (held i) (held (suc i))

  open Run public

  private variable i j k : ℕ

  -- A cut i ≤′ j is built by extending [i,i) one tick at a time.
  window : ∀ r → i ≤′ j → Flow (held r i) (held r j)
  window r ≤′-refl = idle
  window r (≤′-step p) = window r p then tick r _

  cut : ∀ r (p : i ≤′ j) (q : j ≤′ k) →
    window r (ℕ.≤′-trans p q) ≡ window r p then window r q
  cut r p ≤′-refl = sym (idle-last (window r p))
  cut r p (≤′-step q) rewrite cut r p q = then-assoc (window r p) (window r q) (tick r _)

  EventuallyDelivers : Run → ℕ → (List A → Set) → Set
  EventuallyDelivers r i Q = ∃ λ j → ∃ λ (p : i ≤′ j) → Q (delivered (window r p))

  AtLeast : ℕ → List A → Set
  AtLeast n xs = n ≤ length xs

  -- One positive acknowledgement, with no bound on the wait.
  Responsive : Run → Set
  Responsive r = ∀ i → AtLeast 1 (held r i) → EventuallyDelivers r i (AtLeast 1)

  -- Freeze today's debt. Tomorrow's receipts may keep the queue full.
  Settles : Run → Set
  Settles r = ∀ i → EventuallyDelivers r i (held r i ⊑_)

  private
    outstanding : ∀ {x y} (f : Flow x y) → length (delivered f) < length x → AtLeast 1 y
    outstanding {x} {[]} (flow a b eq) short = contradiction
      (ℕ.≤-trans (length-++-≤ˡ x {a}) (ℕ.≤-reflexive (cong length (trans eq (++-identityʳ b)))))
      (ℕ.<⇒≱ short)
    outstanding {y = _ ∷ _} f short = s≤s z≤n

    one-more : ∀ r (p : i ≤′ j) (q : j ≤′ k) {n} →
      AtLeast n (delivered (window r p)) → AtLeast 1 (delivered (window r q)) →
      AtLeast (suc n) (delivered (window r (ℕ.≤′-trans p q)))
    one-more r p q prev next rewrite cut r p q
      | length-++ (delivered (window r p)) {delivered (window r q)}
      | ℕ.+-comm (length (delivered (window r p))) (length (delivered (window r q))) =
      ℕ.+-mono-≤ next prev

    -- Induct on the number owed at i, not on the changing queue length.
    serve : ∀ r → Responsive r → ∀ i n → AtLeast n (held r i) →
      EventuallyDelivers r i (AtLeast n)
    serve r live i 0 _ = i , ≤′-refl , z≤n
    serve r live i (suc n) owed with serve r live i n (ℕ.<⇒≤ owed)
    ... | j , p , prev with ℕ.<-≤-connex n (length (delivered (window r p)))
    ... | inj₁ done = j , p , done
    ... | inj₂ short with live j (outstanding (window r p) (ℕ.≤-<-trans short owed))
    ... | k , q , next = k , ℕ.≤′-trans p q , one-more r p q prev next

    prefix : ∀ (x y : List A) {u v} → x ++ u ≡ y ++ v → length x ≤ length y → x ⊑ y
    prefix [] y eq le = suffix y refl
    prefix (a ∷ x) (b ∷ y) eq (s≤s le) with ∷-injective eq
    ... | refl , rest = prepend (a ∷ []) (prefix x y rest le)

  pays : ∀ {x y} (f : Flow x y) → length x ≤ length (delivered f) → x ⊑ delivered f
  pays {x} f = prefix x (delivered f) (fifo f)

  -- A receipt for the opening word, without seeing any departures.
  -- It has left exactly when the closing stock fits inside the intake.
  turnover : ∀ {x y} (f : Flow x y) → (x ⊑ delivered f) ⇔ length y ≤ length (received f)
  turnover {x} {y} (flow a b eq) = mk⇔ forward backward
    where
    forward : x ⊑ b → length y ≤ length a
    forward (suffix rest p) = ℕ.≤-trans (length-++-≤ʳ y {rest}) (ℕ.≤-reflexive (cong length
      (++-cancelˡ x _ _ (trans (sym (++-assoc x rest y)) (trans (cong (_++ y) p) (sym eq))))))

    backward : length y ≤ length a → x ⊑ b
    backward fits = prefix x b eq (ℕ.+-cancelʳ-≤ (length a) _ _ (ℕ.≤-trans
      (ℕ.≤-reflexive (trans (sym (length-++ x {a})) (trans (cong length eq) (length-++ b {y}))))
      (ℕ.+-monoʳ-≤ (length b) fits)))

  -- A later tick that serves a nonempty queue suffices. If the queue
  -- has emptied meanwhile, some earlier tick must already have served it.
  opportunity : ∀ r → i ≤′ j → AtLeast 1 (held r i) →
    (AtLeast 1 (held r j) → AtLeast 1 (delivered (tick r j))) →
    EventuallyDelivers r i (AtLeast 1)
  opportunity {i} {j} r p due ready with ℕ.<-≤-connex 0 (length (delivered (window r p)))
  ... | inj₁ done = j , p , done
  ... | inj₂ short = suc j , ≤′-step p , one-more r p (≤′-step ≤′-refl) {0} z≤n
    (ready (outstanding (window r p) (ℕ.≤-<-trans short due)))

  settlement : ∀ {r} → Responsive r → Settles r
  settlement {r} live i with serve r live i (length (held r i)) ℕ.≤-refl
  ... | j , p , enough = j , p , pays (window r p) enough

  response : ∀ {r} → Settles r → Responsive r
  response {r} paid i due with paid i
  ... | j , p , suffix rest eq = j , p , ℕ.≤-trans due
    (ℕ.≤-trans (length-++-≤ˡ (held r i) {rest}) (ℕ.≤-reflexive (cong length eq)))

  Closed : Run → ℕ → Set
  Closed r i = ∀ {j} → i ≤′ j → received (tick r j) ≡ []

  private
    closed-window : ∀ r → Closed r i → (p : i ≤′ j) → received (window r p) ≡ []
    closed-window r closed ≤′-refl = refl
    closed-window r closed (≤′-step p) = cong₂ _++_ (closed-window r closed p) (closed p)

    exact : ∀ {x y} (f : Flow x y) → received f ≡ [] → x ⊑ delivered f →
      delivered f ≡ x × y ≡ []
    exact {x} {y} (flow _ _ eq) refl (suffix rest refl) =
      let empty = sym (++-cancelˡ x [] (rest ++ y) (trans eq (++-assoc x rest y)))
      in trans (cong (x ++_) (++-conicalˡ rest y empty)) (++-identityʳ x) ,
         ++-conicalʳ rest y empty

  remainder : ∀ r → Closed r i → (p : i ≤′ j) →
    held r i ≡ delivered (window r p) ++ held r j
  remainder {i} r closed p = trans
    (sym (trans (cong (held r i ++_) (closed-window r closed p)) (++-identityʳ (held r i))))
    (fifo (window r p))

  drain : ∀ {r} → Settles r → ∀ i → Closed r i → ∃ λ j → ∃ λ (p : i ≤′ j) →
    delivered (window r p) ≡ held r i × held r j ≡ []
  drain {r} paid i closed with paid i
  ... | j , p , served = j , p , exact (window r p) (closed-window r closed p) served

  -- Once closed and empty, the queue stays empty. Look from any cut i
  -- to the later of i and j: even the intervening receipts were delivered.
  drained : ∀ r j → Closed r j → held r j ≡ [] → Settles r
  drained r j closed empty i = i ⊔ j , p , suffix (received f)
    (trans (fifo f) (trans (cong (delivered f ++_) clear) (++-identityʳ _)))
    where
    p = ℕ.≤⇒≤′ (ℕ.m≤m⊔n i j)
    q = ℕ.≤⇒≤′ (ℕ.m≤n⊔m i j)
    f = window r p
    clear : held r (i ⊔ j) ≡ []
    clear = ++-conicalʳ (delivered (window r q)) _ (trans (sym (remainder r closed q)) empty)

  module Pipeline (up down : Run)
    (ack : ∀ i → delivered (tick up i) ≡ received (tick down i)) where
    open import Relation.Binary.Reasoning.Preorder ∣ˡ-preorder

    both : Run
    both = run (λ i → held down i ++ held up i)
               (λ i → pipeline (tick up i) (tick down i) (ack i))

    handoff : (p : i ≤′ j) → delivered (window up p) ≡ received (window down p)
    handoff ≤′-refl = refl
    handoff (≤′-step p) = cong₂ _++_ (handoff p) (ack _)

    consolidate : (p : i ≤′ j) →
      pipeline (window up p) (window down p) (handoff p) ≡ window both p
    consolidate {i} ≤′-refl = pipeline-idle (held up i) (held down i)
    consolidate (≤′-step p) = trans
      (interchange (window up p) (tick up _) (window down p) (tick down _) (handoff p) (ack _))
      (cong (_then tick both _) (consolidate p))

    -- Wait for the upstream debt at i, then for the downstream debt at j.
    compose : Settles up → Settles down → Settles both
    compose send forward i with send i
    ... | j , p , sent with forward j
    ... | k , q , paid = k , ℕ.≤′-trans p q , (begin
      held down i ++ held up i                  ∼⟨ prepend (held down i) sent ⟩
      held down i ++ delivered (window up p)    ≡⟨ cong (held down i ++_) (handoff p) ⟩
      held down i ++ received (window down p)   ≡⟨ fifo (window down p) ⟩
      delivered (window down p) ++ held down j  ∼⟨ prepend (delivered (window down p)) paid ⟩
      delivered (window down p then window down q) ≡⟨ cong delivered (sym (cut down p q)) ⟩
      delivered (window down (ℕ.≤′-trans p q))  ≡⟨ cong delivered (consolidate (ℕ.≤′-trans p q)) ⟩
      delivered (window both (ℕ.≤′-trans p q))  ∎)

    -- Conversely, one end-to-end receipt discharges both opening debts.
    downstream : Settles both → Settles down
    downstream paid i with paid i
    ... | j , p , done = j , p , (begin
      held down i               ∼⟨ suffix (held up i) refl ⟩
      held both i               ∼⟨ done ⟩
      delivered (window both p) ≡⟨ cong delivered (sym (consolidate p)) ⟩
      delivered (window down p) ∎)

    upstream : Settles both → Settles up
    upstream paid i with paid i
    ... | j , p , done = j , p , cancel-prefix (held down i) (begin
      held both i                              ∼⟨ done ⟩
      delivered (window both p)                ≡⟨ cong delivered (sym (consolidate p)) ⟩
      delivered (window down p)                ∼⟨ suffix (held down j) refl ⟩
      delivered (window down p) ++ held down j ≡⟨ sym (fifo (window down p)) ⟩
      held down i ++ received (window down p)  ≡⟨ cong (held down i ++_) (sym (handoff p)) ⟩
      held down i ++ delivered (window up p)   ∎)
