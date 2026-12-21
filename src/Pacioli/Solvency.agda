{-# OPTIONS --safe #-}

module Pacioli.Solvency where

open import Algebra.Bundles using (Monoid; Group; AbelianGroup)
open import Algebra.Definitions.RawMagma using (_,_)
import Algebra.Morphism.Structures as Morphism
open import Data.Nat.Base using (ℕ; suc; _+_; _∸_; _≤_)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (∃; _×_; _,_)
open import Function.Base using (id; flip)
open import Function.Bundles using (_⇔_; mk⇔; Equivalence)
open import Level using (0ℓ)
open import Relation.Binary.Core using (Rel; _⇒_)
open import Relation.Binary.Construct.Composition using (_;_)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Unary using (Pred; _⊆_)
open import Relation.Unary.PredicateTransformer using (Pt; ⟨_⟩; [_])
open import Pacioli.Core using (T-Account; _//_; debit; credit; module Pacioli)

module Action {S : Set} where
  Enabled : Rel S 0ℓ → Pred S 0ℓ
  Enabled R x = ∃ (R x)

  sp : Rel S 0ℓ → Pt S 0ℓ
  sp R = ⟨ flip R ⟩

  -- Both readings quantify over actual transitions. Neither promises one.
  adjunction : ∀ (R : Rel S 0ℓ) (P Q : Pred S 0ℓ) → (sp R P ⊆ Q) ⇔ (P ⊆ [ R ] Q)
  adjunction R P Q = mk⇔ {A = sp R P ⊆ Q} {B = P ⊆ [ R ] Q}
    (λ f p step → f (_ , step , p)) (λ { f (_ , step , p) → f p step })

module Solvency where
  open Action
  module P = Pacioli ℕ.+-0-commutativeMonoid ℕ.+-cancelˡ-≡

  -- A debit-balance resource with no borrowing. A profile gives the
  -- least opening stock on the right, and what it leaves on the left.
  Profile = T-Account ℕ

  Runs : Profile → Rel ℕ 0ℓ
  Runs (a // b) x y = ∃ λ k → x ≡ b + k × y ≡ a + k

  deterministic : ∀ p {x y z} → Runs p x y → Runs p x z → y ≡ z
  deterministic (a // b) (i , refl , refl) (j , eq , refl) =
    cong (a +_) (ℕ.+-cancelˡ-≡ b i j eq)

  need : Profile → ℕ → ℕ
  need (a // b) n = b + (n ∸ a)

  necessary : ∀ p {x y n} → Runs p x y → n ≤ y → need p n ≤ x
  necessary (a // b) {n = n} (k , refl , refl) enough =
    ℕ.+-monoʳ-≤ b (ℕ.m≤n+o⇒m∸n≤o n a enough)

  sufficient : ∀ p n → (need p n ≤_) ⊆ ⟨ Runs p ⟩ (n ≤_)
  sufficient (a // b) n ok with ℕ.≤⇒≤″ ok
  ... | k , refl = _ , ((n ∸ a) + k , ℕ.+-assoc b (n ∸ a) k , refl) ,
    ℕ.≤-trans (ℕ.m≤n+m∸n n a) (ℕ.+-monoʳ-≤ a (ℕ.m≤m+n _ k))

  -- The least reserve for an executable Hoare triple. Omitting Enabled
  -- would let a refused withdrawal establish any postcondition.
  reserve : ∀ p m n → (need p n ≤ m) ⇔
    (((m ≤_) ⊆ Enabled (Runs p)) × (sp (Runs p) (m ≤_) ⊆ (n ≤_)))
  reserve p m n = mk⇔
    (λ ok → (λ {x} bound → let y , step , _ = run ok bound in y , step) ,
      H.from (λ bound step → let _ , actual , enough = run ok bound in
        ℕ.≤-trans enough (ℕ.≤-reflexive (deterministic p actual step))))
    (λ { (enabled , post) → let _ , step = enabled ℕ.≤-refl in
      necessary p step (H.to post ℕ.≤-refl step) })
    where
    module H = Equivalence (adjunction (Runs p) (m ≤_) (n ≤_))
    run : need p n ≤ m → (m ≤_) ⊆ ⟨ Runs p ⟩ (n ≤_)
    run ok bound = sufficient p n (ℕ.≤-trans ok bound)

  -- Only the first action's output can fund the second action's input.
  infixl 6 _▷_
  _▷_ : Profile → Profile → Profile
  (a // b) ▷ (c // d) = (c + (a ∸ d)) // (b + (d ∸ a))

  private
    -- The least common intermediate stock, and all solutions above it.
    clear : ∀ a d → a + (d ∸ a) ≡ d + (a ∸ d)
    clear 0 0 = refl
    clear 0 (suc d) = sym (ℕ.+-identityʳ (suc d))
    clear (suc a) 0 = ℕ.+-identityʳ (suc a)
    clear (suc a) (suc d) = cong suc (clear a d)

    match : ∀ a d {i j} → a + i ≡ d + j →
      ∃ λ k → i ≡ (d ∸ a) + k × j ≡ (a ∸ d) + k
    match 0 0 refl = _ , refl , refl
    match 0 (suc d) refl = _ , refl , refl
    match (suc a) 0 refl = _ , refl , refl
    match (suc a) (suc d) eq = match a d (ℕ.suc-injective eq)

  join : ∀ p q → Runs p ; Runs q ⇒ Runs (p ▷ q)
  join (a // b) (c // d) (_ , (i , refl , refl) , (j , eq , refl)) with match a d eq
  ... | k , refl , refl = k , sym (ℕ.+-assoc b (d ∸ a) k) , sym (ℕ.+-assoc c (a ∸ d) k)

  split : ∀ p q → Runs (p ▷ q) ⇒ Runs p ; Runs q
  split (a // b) (c // d) (k , refl , refl) = _ ,
    ((d ∸ a) + k , ℕ.+-assoc b (d ∸ a) k , refl) ,
    ((a ∸ d) + k , middle , ℕ.+-assoc c (a ∸ d) k)
    where
    middle : a + ((d ∸ a) + k) ≡ d + ((a ∸ d) + k)
    middle = trans (sym (ℕ.+-assoc a _ k))
      (trans (cong (_+ k) (clear a d)) (ℕ.+-assoc d _ k))

  need-▷ : ∀ p q n → need (p ▷ q) n ≡ need p (need q n)
  need-▷ p q n = ℕ.≤-antisym forward backward
    where
    forward : need (p ▷ q) n ≤ need p (need q n)
    forward with sufficient p (need q n) ℕ.≤-refl
    ... | y , f , ok with sufficient q n ok
    ... | z , g , done = necessary (p ▷ q) (join p q (y , f , g)) done

    backward : need p (need q n) ≤ need (p ▷ q) n
    backward with sufficient (p ▷ q) n ℕ.≤-refl
    ... | z , step , done with split p q step
    ... | y , f , g = necessary p f (necessary q g done)

  minimum : ∀ p → Runs p (credit p) (debit p)
  minimum p = 0 , sym (ℕ.+-identityʳ _) , sym (ℕ.+-identityʳ _)

  bounds : ∀ p {x y} → Runs p x y → credit p ≤ x × debit p ≤ y
  bounds p (k , refl , refl) = ℕ.m≤m+n _ k , ℕ.m≤m+n _ k

  faithful : ∀ p q → (Runs p ⇒ Runs q) → (Runs q ⇒ Runs p) → p ≡ q
  faithful p q to from =
    let b≤d , a≤c = bounds p (from (minimum q))
        d≤b , c≤a = bounds q (to (minimum p))
    in cong₂ _//_ (ℕ.≤-antisym a≤c c≤a) (ℕ.≤-antisym b≤d d≤b)

  ▷-assoc : ∀ p q r → (p ▷ q) ▷ r ≡ p ▷ (q ▷ r)
  ▷-assoc p q r = faithful _ _ forward backward
    where
    forward : Runs ((p ▷ q) ▷ r) ⇒ Runs (p ▷ (q ▷ r))
    forward step with split (p ▷ q) r step
    ... | z , fg , h with split p q fg
    ... | y , f , g = join p (q ▷ r) (y , f , join q r (z , g , h))

    backward : Runs (p ▷ (q ▷ r)) ⇒ Runs ((p ▷ q) ▷ r)
    backward step with split p (q ▷ r) step
    ... | y , f , gh with split q r gh
    ... | z , g , h = join (p ▷ q) r (z , join p q (y , f , g) , h)

  ▷-identityˡ : ∀ p → P.εᵀ ▷ p ≡ p
  ▷-identityˡ (a // b) rewrite ℕ.0∸n≡0 b | ℕ.+-identityʳ a = refl

  ▷-identityʳ : ∀ p → p ▷ P.εᵀ ≡ p
  ▷-identityʳ (a // b) rewrite ℕ.0∸n≡0 a | ℕ.+-identityʳ b = refl

  bicyclic : Monoid 0ℓ 0ℓ
  bicyclic = record
    { Carrier = Profile ; _≈_ = _≡_ ; _∙_ = _▷_ ; ε = P.εᵀ
    ; isMonoid = record
      { isSemigroup = record
        { isMagma = record { isEquivalence = ≡.isEquivalence ; ∙-cong = cong₂ _▷_ }
        ; assoc = ▷-assoc }
      ; identity = ▷-identityˡ , ▷-identityʳ }
    }

  -- Reversal undoes an actual run. The round trip retains its guard.
  undo : ∀ p {x y} → Runs p x y → Runs (p P.⁻¹ᵀ) y x
  undo p (k , input , output) = k , output , input

  round-trip : ∀ p → p ▷ (p P.⁻¹ᵀ) ≡ (credit p // credit p)
  round-trip (a // b) rewrite ℕ.n∸n≡0 a | ℕ.+-identityʳ b = refl

  post-▷ : ∀ p q → (p ▷ q) P.≈ᵀ (p P.∙ᵀ q)
  post-▷ (a // b) (c // d) rewrite ℕ.+-comm a c =
    P.∙ᵀ-cong {c // b} {c // b} {(a ∸ d) // (d ∸ a)} {a // d}
      refl (trans (ℕ.+-comm (a ∸ d) d) (sym (clear a d)))

  module Posting = Morphism.MonoidMorphisms (Monoid.rawMonoid bicyclic)
    (AbelianGroup.rawMonoid P.abelianGroup)

  quotient : Posting.IsMonoidHomomorphism id
  quotient = record
    { isMagmaHomomorphism = record
      { isRelHomomorphism = record { cong = λ { refl → refl } }
      ; homo = post-▷ }
    ; ε-homo = refl }

  balance : ∀ p {x y} → Runs p x y → p P.≈ᵀ (y // x)
  balance (a // b) (k , refl , refl) =
    trans (cong (a +_) (ℕ.+-comm b k)) (sym (ℕ.+-assoc a k b))

  -- Equality in the group only asks for ONE common run. Compare faithful.
  common-run : ∀ p q → (p P.≈ᵀ q) ⇔ (∃ λ x → ∃ λ y → Runs p x y × Runs q x y)
  common-run p@(a // b) q@(c // d) = mk⇔
    (λ eq → b + d , a + d , (d , refl , refl) , (b , ℕ.+-comm b d , eq))
    (λ { (x , y , f , g) → P.≈ᵀ-trans {p} {y // x} {q} (balance p f) (sym (balance q g)) })

  -- Prepend a deposit to turn a particular run into a profile identity.
  prefund : ∀ p {x y} → Runs p x y → (x // 0) ▷ p ≡ (y // 0)
  prefund (a // b) (k , refl , refl) = cong₂ _//_
    (cong (a +_) (ℕ.m+n∸m≡n b k)) (ℕ.m≤n⇒m∸n≡0 (ℕ.m≤m+n b k))

  module GroupReport {v r} (G : Group v r) where
    module G = Group G
    open import Algebra.Properties.Group G using (∙-cancelˡ; inverseˡ-unique)
    module Report = Morphism.MonoidMorphisms (Monoid.rawMonoid bicyclic) G.rawMonoid
    module Factor = Morphism.GroupMorphisms (AbelianGroup.rawGroup P.abelianGroup) G.rawGroup

    module _ (f : Profile → G.Carrier) (hom : Report.IsMonoidHomomorphism f) where
      private
        module F = Report.IsMonoidHomomorphism hom

        funded : ∀ p {x y} → Runs p x y → (f (x // 0) G.∙ f p) G.≈ f (y // 0)
        funded p {x} step = G.trans (G.sym (F.homo (x // 0) p)) (F.⟦⟧-cong (prefund p step))

      forget : ∀ {p q} → p P.≈ᵀ q → f p G.≈ f q
      forget {p} {q} eq with Equivalence.to (common-run p q) eq
      ... | x , y , u , v = ∙-cancelˡ (f (x // 0)) _ _
        (G.trans (funded p u) (G.sym (funded q v)))

      private
        add : ∀ p q → f (p P.∙ᵀ q) G.≈ (f p G.∙ f q)
        add p q = G.trans (G.sym (forget (post-▷ p q))) (F.homo p q)

      -- The quotient is id on representatives, so the factor has to be
      -- the very same function. The target need not be commutative.
      factor : Factor.IsGroupHomomorphism f
      factor = record
        { isMonoidHomomorphism = record
          { isMagmaHomomorphism = record
            { isRelHomomorphism = record { cong = forget }
            ; homo = add }
          ; ε-homo = F.ε-homo }
        ; ⁻¹-homo = λ p → inverseˡ-unique _ _ (G.trans (G.sym (add (p P.⁻¹ᵀ) p))
            (G.trans (forget (P.∙ᵀ-inverseˡ p)) F.ε-homo)) }

module Liquidity where
  open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; +≤+)
  import Data.Integer.Properties as ℤ
  open import Data.List.Base using (List; []; _∷_; _++_)
  open import Data.List.Relation.Unary.All using (All; []; _∷_)
  open import Data.List.Scans.Base using (scanl)
  open import Data.Nat.Base using (z≤n; s≤s; _⊔_)
  open import Pacioli.Adequacy using (module Futures)
  open import Pacioli.Integers using (module ScalarIntegerReading)
  open ScalarIntegerReading using (fromℤ)
  open Solvency

  -- Each signed change is atomic. Compose the changes in register order.
  profile : List ℤ → Profile
  profile [] = P.εᵀ
  profile (δ ∷ rest) = fromℤ δ ▷ profile rest

  opening : List ℤ → ℕ
  opening ds = credit (profile ds)

  private
    payment : ∀ x d n → (d + n ≤ x) ⇔ (+ n ℤ.≤ x ℤ.⊖ d)
    payment x 0 n = mk⇔ +≤+ (λ { (+≤+ ok) → ok })
    payment 0 (suc d) n = mk⇔ (λ ()) (λ ())
    payment (suc x) (suc d) n rewrite ℤ.[1+m]⊖[1+n]≡m⊖n x d =
      mk⇔ (λ { (s≤s ok) → H.to ok }) (λ ok → s≤s (H.from ok))
      where module H = Equivalence (payment x d n)

    step : ∀ x δ n → (need (fromℤ δ) n ≤ x) ⇔ (+ n ℤ.≤ + x ℤ.+ δ)
    step x -[1+ d ] n = payment x (suc d) n
    step x (+ a) n rewrite ℕ.+-comm x a = mk⇔
      (λ ok → +≤+ (ℕ.≤-trans (ℕ.m≤n+m∸n n a) (ℕ.+-monoʳ-≤ a ok)))
      (λ { (+≤+ ok) → ℕ.m≤n+o⇒m∸n≤o n a ok })

  -- Independently run the register forwards, including the opening cut.
  no-overdraft : ∀ ds b → (+ opening ds ℤ.≤ b) ⇔
    All (ℤ.0ℤ ℤ.≤_) (scanl ℤ._+_ b ds)
  no-overdraft [] b = mk⇔ (λ ok → ok ∷ []) (λ { (ok ∷ []) → ok })
  no-overdraft (δ ∷ ds) -[1+ x ] = mk⇔ (λ ()) (λ { (() ∷ _) })
  no-overdraft (δ ∷ ds) (+ x) = mk⇔
    (λ { (+≤+ ok) → +≤+ z≤n ∷ Tail.to (First.to ok) })
    (λ { (_ ∷ rest) → +≤+ (First.from (Tail.from rest)) })
    where
    module First = Equivalence (step x δ (opening ds))
    module Tail = Equivalence (no-overdraft ds (+ x ℤ.+ δ))

  profile-++ : ∀ h k → profile (h ++ k) ≡ profile h ▷ profile k
  profile-++ [] k = sym (▷-identityˡ (profile k))
  profile-++ (δ ∷ h) k rewrite profile-++ h k = sym (▷-assoc (fromℤ δ) (profile h) (profile k))

  private
    withdraw : ∀ n → fromℤ (ℤ.- (+ n)) ≡ (0 // n)
    withdraw 0 = refl
    withdraw (suc n) = refl

  -- Every profile has a two-line representative: pay b, then receive a.
  realise : ∀ a b → profile (ℤ.- (+ b) ∷ + a ∷ []) ≡ (a // b)
  realise a b = trans (cong₂ _▷_ (withdraw b) (▷-identityʳ (a // 0)))
    (cong₂ _//_ (ℕ.+-identityʳ a) (ℕ.+-identityʳ b))

  module Funding = Futures opening

  private
    probe : ∀ h n → opening (h ++ ℤ.- (+ n) ∷ []) ≡ need (profile h) n
    probe h n = cong credit (trans (profile-++ h (ℤ.- (+ n) ∷ []))
      (cong (profile h ▷_) (trans (▷-identityʳ (fromℤ (ℤ.- (+ n)))) (withdraw n))))

    -- If today's requirements agree, withdraw the larger closing stock.
    -- Neither subtraction truncates, so equal shortfalls force equal stocks.
    separate : ∀ p q → credit p ≡ credit q →
      need p (debit p ⊔ debit q) ≡ need q (debit p ⊔ debit q) → p ≡ q
    separate (a // b) (c // .b) refl eq = cong (_// b) (ℕ.∸-cancelˡ-≡
      (ℕ.m≤m⊔n a c) (ℕ.m≤n⊔m a c) (ℕ.+-cancelˡ-≡ b _ _ eq))

  -- Exactly the distinctions needed to resume the opening-balance query.
  same-future : ∀ h k → (profile h ≡ profile k) ⇔ Funding.SameFuture h k
  same-future h k = mk⇔ forward backward
    where
    forward : profile h ≡ profile k → Funding.SameFuture h k
    forward eq u = cong credit (trans (profile-++ h u)
      (trans (cong (_▷ profile u) eq) (sym (profile-++ k u))))

    backward : Funding.SameFuture h k → profile h ≡ profile k
    backward same = separate (profile h) (profile k) (Funding.answers {h} {k} same)
      (trans (sym (probe h n)) (trans (same (ℤ.- (+ n) ∷ [])) (probe k n)))
      where n = debit (profile h) ⊔ debit (profile k)
