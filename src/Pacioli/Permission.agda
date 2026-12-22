{-# OPTIONS --safe #-}

module Pacioli.Permission where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base as Fin using (Fin; toℕ; fromℕ<; inject₁)
import Data.Fin.Properties as Fin
open import Data.List.Base using (List; []; _∷_; [_]; replicate)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; suc; _+_; _∸_; _⊓_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Bundles using (_⇔_; mk⇔; Equivalence; _↪_; mk↪)
open import Relation.Binary.Definitions using (Decidable; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable.Core using (yes; no; map′)
open import Relation.Nullary.Negation.Core using (¬_)
open import Pacioli.Core using (_//_)
open import Pacioli.Distinctions
open import Pacioli.RingBuffer

module Permission (N : ℕ) where
  open RingBuffer N

  data Request : Set where read write : Request

  infix 4 _⊢_ _≈_

  -- A plan must run without a refusal. It cannot inspect the counters,
  -- the contents of the ring or even the final state.
  data _⊢_ (b : Verified) : List Request → Set where
    stop : b ⊢ []
    put : ∀ {u} (ok : HasRoom (state b)) → enqueueᵛ b ok ⊢ u → b ⊢ (write ∷ u)
    get : ∀ {u} (ok : HasItem (state b)) → dequeueᵛ b ok ⊢ u → b ⊢ (read ∷ u)

  _≈_ : Verified → Verified → Set
  a ≈ b = account (state a) P.≈ᵀ account (state b)

  space : Verified → ℕ
  space b = Free (state b)

  private
    bounded : ∀ b → space b ≤ N
    bounded b = subst (space b ≤_) (balanceSheet _ (proof b)) (ℕ.m≤n+m _ _)

    -- At fixed capacity, [N // free] represents the occupied stock.
    normal : ∀ b → account (state b) P.≈ᵀ (N // space b)
    normal b = trans (ℕ.m+[n∸m]≡n (noOverflow (proof b))) (ℕ.+-comm _ N)

    from-space : ∀ a b → space a ≡ space b → a ≈ b
    from-space a b eq = P.≈ᵀ-trans {account (state a)} {N // space a} {account (state b)}
      (normal a) (sym (trans (cong (head (state b) +_) eq) (normal b)))

    same-space : ∀ a b → a ≈ b → space a ≡ space b
    same-space a b eq = ℕ.+-cancelˡ-≡ N _ _ (sym
      (P.≈ᵀ-trans {N // space a} {account (state a)} {N // space b} (sym (normal a))
        (P.≈ᵀ-trans {account (state a)} {account (state b)} {N // space b} eq (normal b))))

    same-stock : ∀ a b → a ≈ b → Occupancy (state a) ≡ Occupancy (state b)
    same-stock a b eq = ℕ.+-cancelʳ-≡ (space a) _ _ (trans (balanceSheet _ (proof a))
      (sym (trans (cong (Occupancy (state b) +_) (same-space a b eq)) (balanceSheet _ (proof b)))))

  -- Equal accounts pass the same guards and remain equal after posting.
  replay : ∀ a b {u} → a ≈ b → a ⊢ u → b ⊢ u
  replay a b eq stop = stop
  replay a b eq (put ok rest) = put room (replay (enqueueᵛ a ok) (enqueueᵛ b room) (cong suc eq) rest)
    where
    room : HasRoom (state b)
    room = ℕ.m∸n≢0⇒n<m λ zero → ℕ.m>n⇒m∸n≢0 ok (trans (same-space a b eq) zero)
  replay a b eq (get ok rest) = get item (replay (dequeueᵛ a ok) (dequeueᵛ b item)
    (trans (ℕ.+-suc _ _) (trans (cong suc eq) (sym (ℕ.+-suc _ _)))) rest)
    where
    item : HasItem (state b)
    item = ℕ.m∸n≢0⇒n<m λ zero → ℕ.m>n⇒m∸n≢0 ok (trans (same-stock a b eq) zero)

  check : Decidable _⊢_
  check b [] = yes stop
  check b (write ∷ u) with head (state b) ℕ.<? tail (state b) + N
  ... | no full = no λ { (put ok _) → full ok }
  ... | yes room = map′ (put room)
    (λ { (put ok rest) → replay (enqueueᵛ b ok) (enqueueᵛ b room) refl rest })
    (check (enqueueᵛ b room) u)
  check b (read ∷ u) with tail (state b) ℕ.<? head (state b)
  ... | no dry = no λ { (get ok _) → dry ok }
  ... | yes item = map′ (get item)
    (λ { (get ok rest) → replay (dequeueᵛ b ok) (dequeueᵛ b item) refl rest })
    (check (dequeueᵛ b item) u)

  open Questions _⊢_ check public renaming (SameAnswers to SameOptions)

  -- The write-only fragment already separates every pair we need.
  burst : ∀ b n → (b ⊢ replicate n write) ⇔ (n ≤ space b)
  burst b 0 = mk⇔ (λ _ → z≤n) (λ _ → stop)
  burst b (suc n) = mk⇔
    (λ { (put ok rest) → subst (suc n ≤_) (sym (ℕ.∸-suc ok))
          (s≤s (Equivalence.to (burst (enqueueᵛ b ok) n) rest)) })
    (λ fits → let ok = ℕ.m∸n≢0⇒n<m (ℕ.m<n⇒n≢0 fits)
      in put ok (Equivalence.from (burst (enqueueᵛ b ok) n)
        (ℕ.≤-pred (subst (suc n ≤_) (ℕ.∸-suc ok) fits))))

  identify : ∀ a b → (∀ n → (a ⊢ replicate n write) ⇔ (b ⊢ replicate n write)) → a ≈ b
  identify a b same = from-space a b (ℕ.≤-antisym
    (Equivalence.to (burst b _) (Equivalence.to (same _) (Equivalence.from (burst a _) ℕ.≤-refl)))
    (Equivalence.to (burst a _) (Equivalence.from (same _) (Equivalence.from (burst b _) ℕ.≤-refl))))

  permission : ∀ a b → SameOptions a b ⇔ (a ≈ b)
  permission a b = mk⇔ (λ same → identify a b (λ n → same (replicate n write)))
    (λ eq u → mk⇔ (replay a b eq) (replay b a (sym eq)))

  private
    separate : ∀ a b → space b < space a →
      (a ⊢ replicate (suc (space b)) write) × ¬ (b ⊢ replicate (suc (space b)) write)
    separate a b lt = Equivalence.from (burst a _) lt , λ p → ℕ.1+n≰n (Equivalence.to (burst b _) p)

  -- Ask for one write more than the fuller ring can accept.
  witness : ∀ a b → ¬ (a ≈ b) → a # b
  witness a b apart with ℕ.<-cmp (space a) (space b)
  ... | tri< lt _ _ = _ , inj₂ (separate b a lt)
  ... | tri≈ _ eq _ = ⊥-elim (apart (from-space a b eq))
  ... | tri> _ _ gt = _ , inj₁ (separate a b gt)

  distinction : ∀ a b → (a # b) ⇔ (¬ (a ≈ b))
  distinction a b = mk⇔
    (λ apart eq → Equivalence.to (agreement a b) (Equivalence.from (permission a b) eq) apart)
    (witness a b)

  -- We may only try a hypothetical write on a saved record. A success
  -- returns the next record. The observer knows neither save nor its laws.
  module Observer {Record : Set} (tryWrite : Record → Maybe Record) where
    room : ℕ → Record → ℕ
    room 0 r = 0
    room (suc k) r with tryWrite r
    ... | nothing = 0
    ... | just r′ = suc (room k r′)

    balance : Record → ℕ
    balance r = N ∸ room N r

    module Exact (save : Verified → Record)
                 (accept : ∀ b ok → tryWrite (save b) ≡ just (save (enqueueᵛ b ok)))
                 (refuse : ∀ b → ¬ HasRoom (state b) → tryWrite (save b) ≡ nothing) where

      count : ∀ k b → room k (save b) ≡ k ⊓ space b
      count 0 b = refl
      count (suc k) b with head (state b) ℕ.<? tail (state b) + N
      ... | no full rewrite refuse b full =
        sym (cong (suc k ⊓_) (ℕ.m≤n⇒m∸n≡0 (ℕ.≮⇒≥ full)))
      ... | yes ok rewrite accept b ok =
        trans (cong suc (count k (enqueueᵛ b ok))) (sym (cong (suc k ⊓_) (ℕ.∸-suc ok)))

      free : ∀ b → room N (save b) ≡ space b
      free b = trans (count N b) (ℕ.m≥n⇒m⊓n≡n (bounded b))

      recover : ∀ b → balance (save b) ≡ Occupancy (state b)
      recover b = trans (cong (N ∸_) (free b))
        (trans (cong (_∸ space b) (sym (balanceSheet _ (proof b)))) (ℕ.m+n∸n≡m _ (space b)))

      -- Even mixed read/write plans cannot separate equal records.
      adequate : Audit.Adequate save
      adequate a b eq = Equivalence.from (permission a b) (from-space a b
        (trans (sym (free a)) (trans (cong (room N) eq) (free b))))

      -- Encode i by saving a ring with i writes and no reads. The
      -- observer decodes it, so the record has at least N + 1 values.
      lower-bound : Fin (suc N) ↪ Record
      lower-bound = mk↪ {to = λ i → save (initial i)} {from = decode} λ { {i} refl →
        Fin.toℕ-injective (trans (Fin.toℕ-fromℕ< _) (recover (initial i))) }
        where
        initial : Fin (suc N) → Verified
        initial i = verified (ring (toℕ i) 0) (safe z≤n (ℕ.≤-pred (Fin.toℕ<n i)))

        decode : Record → Fin (suc N)
        decode r = fromℕ< (s≤s (ℕ.m∸n≤m N (room N r)))

  -- The bound is attained. Store the number of remaining write tickets.
  module Tickets where
    save : Verified → Fin (suc N)
    save b = fromℕ< (s≤s (bounded b))

    use : Fin (suc N) → Maybe (Fin (suc N))
    use Fin.zero = nothing
    use (Fin.suc i) = just (inject₁ i)

    refund : Fin (suc N) → Maybe (Fin (suc N))
    refund i with toℕ i ℕ.<? N
    ... | yes ok = just (fromℕ< (s≤s ok))
    ... | no _ = nothing

    private
      value : ∀ b → toℕ (save b) ≡ space b
      value b = Fin.toℕ-fromℕ< _

      spend : ∀ i j → toℕ i ≡ suc (toℕ j) → use i ≡ just j
      spend (Fin.suc i) j eq = cong just (Fin.toℕ-injective
        (trans (Fin.toℕ-inject₁ i) (ℕ.suc-injective eq)))

      gain : ∀ b ok → space (dequeueᵛ b ok) ≡ suc (toℕ (save b))
      gain b ok = trans (ℕ.∸-suc (noOverflow (proof b))) (cong suc (sym (value b)))

    write-ok : ∀ b ok → use (save b) ≡ just (save (enqueueᵛ b ok))
    write-ok b ok = spend _ _ (trans (value b)
      (trans (ℕ.∸-suc ok) (cong suc (sym (value (enqueueᵛ b ok))))))

    write-full : ∀ b → ¬ HasRoom (state b) → use (save b) ≡ nothing
    write-full b full = cong use (Fin.toℕ-injective {j = Fin.zero}
      (trans (value b) (ℕ.m≤n⇒m∸n≡0 (ℕ.≮⇒≥ full))))

    read-ok : ∀ b ok → refund (save b) ≡ just (save (dequeueᵛ b ok))
    read-ok b ok with toℕ (save b) ℕ.<? N
    ... | no dry = ⊥-elim (dry (subst (_≤ N) (gain b ok) (bounded (dequeueᵛ b ok))))
    ... | yes lt = cong just (Fin.toℕ-injective (trans (Fin.toℕ-fromℕ< (s≤s lt))
      (sym (trans (value (dequeueᵛ b ok)) (gain b ok)))))

    read-empty : ∀ b → ¬ HasItem (state b) → refund (save b) ≡ nothing
    read-empty b dry with toℕ (save b) ℕ.<? N
    ... | no _ = refl
    ... | yes lt = ⊥-elim (ℕ.<-irrefl (trans (value b) (trans
      (sym (cong (_+ space b) (ℕ.m≤n⇒m∸n≡0 (ℕ.≮⇒≥ dry)))) (balanceSheet _ (proof b)))) lt)

    open Observer use public
    open Exact save write-ok write-full public

module FourWrites where
  open import Data.Bool.Base using (Bool; true)
  open import Data.Unit.Base using (tt)
  open import Relation.Nullary.Decidable.Core using (does; toWitness; toWitnessFalse)
  open RingBuffer 4
  open Permission 4

  w = enqueueᵛ empty (s≤s z≤n)
  ww = enqueueᵛ w (s≤s (s≤s z≤n))
  www = enqueueᵛ ww (s≤s (s≤s (s≤s z≤n)))
  full = enqueueᵛ www ℕ.≤-refl
  wwr = dequeueᵛ ww (s≤s z≤n)
  wr = dequeueᵛ w ℕ.≤-refl
  wwrr = dequeueᵛ wwr ℕ.≤-refl

  ready : Verified → Bool
  ready b = does (check b [ write ])

  module Flag = Audit ready

  probe : List Request
  probe = proj₁ (witness w www (λ ()))

  two : probe ≡ write ∷ write ∷ []
  two = refl

  ambiguous : Flag.Ambiguous true
  ambiguous = probe , (w , refl , toWitness {a? = check w probe} tt) ,
    www , refl , toWitnessFalse {a? = check www probe} tt

  -- These two agree on every plan, yet belong to the same bad block.
  same : SameOptions w wwr
  same = Equivalence.from (permission w wwr) refl

  via-fuller : Flag.Implication w wwr
  via-fuller = Flag.bridge refl ambiguous

  -- A finer record can answer every permission question and still fail
  -- to reproduce itself on the next read. Print lifetime deliveries only
  -- when the ring closes empty. Each successful write clears the field.
  module AtClose where
    delivered : Verified → ℕ
    delivered b with tail (state b) ℕ.<? head (state b)
    ... | yes _ = 0
    ... | no _ = tail (state b)

    save : Verified → ℕ × ℕ
    save b = space b , delivered b

    tryWrite : ℕ × ℕ → Maybe (ℕ × ℕ)
    tryWrite (0 , _) = nothing
    tryWrite (suc n , _) = just (n , 0)

    private
      reset : ∀ b ok → delivered (enqueueᵛ b ok) ≡ 0
      reset b ok with tail (state b) ℕ.<? suc (head (state b))
      ... | yes _ = refl
      ... | no dry = ⊥-elim (dry (s≤s (noUnderflow (proof b))))

      accept : ∀ b ok → tryWrite (save b) ≡ just (save (enqueueᵛ b ok))
      accept b ok rewrite ℕ.∸-suc ok | reset b ok = refl

      refuse : ∀ b → ¬ HasRoom (state b) → tryWrite (save b) ≡ nothing
      refuse b full = cong (λ n → tryWrite (n , delivered b)) (ℕ.m≤n⇒m∸n≡0 (ℕ.≮⇒≥ full))

    open Observer.Exact tryWrite save accept refuse public

    no-reader : ∀ (tryRead : ℕ × ℕ → Maybe (ℕ × ℕ)) →
      (∀ b ok → tryRead (save b) ≡ just (save (dequeueᵛ b ok))) → ⊥
    no-reader tryRead reads with trans (sym (reads w ℕ.≤-refl)) (reads wwr ℕ.≤-refl)
    ... | ()
