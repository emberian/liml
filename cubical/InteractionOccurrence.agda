{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionOccurrence where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Isomorphism using (Iso; iso)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
open import Cubical.Relation.Nullary using (Discrete; yes; no)

module For {e s o} (E : Type e) (eq : Discrete E)
    (State : Type s) (step : State → E → State) (O : Type o) (view : State → O) where

  run : State → List E → State
  run x [] = x
  run x (a ∷ xs) = run (step x a) xs

  run-append : ∀ x p q → run x (p ++ q) ≡ run (run x p) q
  run-append x [] q = refl
  run-append x (a ∷ p) q = run-append (step x a) p q

  -- The remembered value is scoped to this stream. The first occurrence
  -- is always delivered, including when capture reopens at an arbitrary cut.
  after : E → List E → List E
  after u [] = []
  after u (a ∷ xs) with eq u a
  ... | yes _ = after a xs
  ... | no _ = a ∷ after a xs

  compress : List E → List E
  compress [] = []
  compress (a ∷ xs) = a ∷ after a xs

  Future : State → State → Type (ℓ-max e o)
  Future x y = (suffix : List E) → view (run x suffix) ≡ view (run y suffix)

  record Same (x y : State) : Type (ℓ-max e o) where
    coinductive
    field
      now : view x ≡ view y
      later : (a : E) → Same (step x a) (step y a)
  open Same public

  unfold : ∀ {x y} → Future x y → Same x y
  now (unfold h) = h []
  later (unfold h) a = unfold (λ xs → h (a ∷ xs))

  observe : ∀ {x y} → Same x y → Future x y
  observe h [] = now h
  observe h (a ∷ xs) = observe (later h a) xs

  η-future : ∀ {x y} (h : Future x y) xs → observe (unfold h) xs ≡ h xs
  η-future h [] = refl
  η-future h (a ∷ xs) = η-future (λ rest → h (a ∷ rest)) xs

  η-same : ∀ {x y} (h : Same x y) → unfold (observe h) ≡ h
  now (η-same h i) = now h
  later (η-same h i) a = η-same (later h a) i

  futures : ∀ x y → Iso (Future x y) (Same x y)
  futures x y = iso unfold observe η-same (λ h → funExt (η-future h))

  Stable : State → Type (ℓ-max e o)
  Stable x = (past : List E) (a : E) → let y = step (run x past) a in Future (step y a) y

  Sound : State → Type (ℓ-max e o)
  Sound x = (xs : List E) → view (run x (compress xs)) ≡ view (run x xs)

  at-next : ∀ {x} → Stable x → (a : E) → Stable (step x a)
  at-next h a past = h (a ∷ past)

  -- The consumer of a captured stream may send fresh, unsquashed events.
  -- Compare the entire future after the recorded prefix, including an
  -- arbitrary continuation that starts with the same value as its last one.
  private
    after-residual : ∀ x → Stable x → ∀ a xs →
      Future (run (step x a) (after a xs)) (run (step x a) xs)
    after-residual x h a [] tail = refl
    after-residual x h a (b ∷ xs) tail with eq a b
    ... | yes p = subst (λ u → view (run (run (step x u) (after b xs)) tail)
                             ≡ view (run (run (step (step x u) b) xs) tail)) (sym p)
      (after-residual x h b xs tail
       ∙ cong view (sym (run-append (step x b) xs tail))
       ∙ sym (h [] b (xs ++ tail))
       ∙ cong view (run-append (step (step x b) b) xs tail))
    ... | no _ = after-residual (step x a) (at-next h a) b xs tail

  sufficient : ∀ x → Stable x → Sound x
  sufficient x h [] = refl
  sufficient x h (a ∷ xs) = after-residual x h a xs []

  private
    drop-equal : ∀ a xs → after a (a ∷ xs) ≡ after a xs
    drop-equal a xs with eq a a
    ... | yes _ = refl
    ... | no n = Empty.rec (n refl)

    drop-next : ∀ u a xs → after u (a ∷ a ∷ xs) ≡ after u (a ∷ xs)
    drop-next u a xs with eq u a
    ... | yes _ = drop-equal a xs
    ... | no _ = cong (a ∷_) (drop-equal a xs)

    drop-after-prefix : ∀ u p a xs →
      after u (p ++ a ∷ a ∷ xs) ≡ after u (p ++ a ∷ xs)
    drop-after-prefix u [] = drop-next u
    drop-after-prefix u (b ∷ p) a xs with eq u b
    ... | yes _ = drop-after-prefix b p a xs
    ... | no _ = cong (b ∷_) (drop-after-prefix b p a xs)

  duplicate : ∀ p a xs →
    compress (p ++ a ∷ a ∷ xs) ≡ compress (p ++ a ∷ xs)
  duplicate [] a xs = cong (a ∷_) (drop-equal a xs)
  duplicate (b ∷ p) a xs = cong (b ∷_) (drop-after-prefix b p a xs)

  necessary : ∀ x → Sound x → Stable x
  necessary x h p a xs =
    cong view (sym (run-append x p (a ∷ a ∷ xs)))
    ∙ sym (h (p ++ a ∷ a ∷ xs))
    ∙ cong (λ hist → view (run x hist)) (duplicate p a xs)
    ∙ h (p ++ a ∷ xs)
    ∙ cong view (run-append x p (a ∷ xs))

  ResidualIdempotent : State → Type (ℓ-max e o)
  ResidualIdempotent x = (past : List E) (a : E) →
    let y = step (run x past) a in Same (step y a) y

  lower : ∀ x → ResidualIdempotent x → Sound x
  lower x h = sufficient x (λ past a → observe (h past a))

  recover : ∀ x → Sound x → ResidualIdempotent x
  recover x h past a = unfold (necessary x h past a)

  capture : ∀ x → Stable x → (past : List E) →
    Same (run x (compress past)) (run x past)
  capture x h [] = unfold (λ _ → refl)
  capture x h (a ∷ xs) = unfold (after-residual x h a xs)

  -- When observation equality is a proposition so are the two global
  -- properties. Here the criterion is an isomorphism of their proof spaces.
  set-criterion : isSet O → ∀ x → Iso (Stable x) (Sound x)
  set-criterion setO x = iso (sufficient x) (necessary x)
    (λ _ → funExt (λ _ → setO _ _ _ _))
    (λ _ → funExt (λ _ → funExt (λ _ → funExt (λ _ → setO _ _ _ _))))

  -- Return a particular duplicate and a distinguishing finite continuation.
  -- This computes from one failed comparison; it does not decide stability
  -- of a resident from all possible inputs.
  record Loss (x : State) : Type (ℓ-max e o) where
    constructor loss
    field
      before : List E
      event : E
      following : List E
      detects : let y = step (run x before) event in
        (view (run (step y event) following) ≡ view (run y following)) → ⊥

  private
    extend : ∀ x a → Loss (step x a) → Loss x
    extend x a (loss p b xs n) = loss (a ∷ p) b xs n

    diagnose-after : Discrete O → ∀ x a xs →
      ((view (run (step x a) (after a xs)) ≡ view (run (step x a) xs)) → ⊥) → Loss x
    diagnose-after d x a [] fail = Empty.rec (fail refl)
    diagnose-after d x a (b ∷ xs) fail with eq a b
    ... | no _ = extend x a (diagnose-after d (step x a) b xs fail)
    ... | yes p with d (view (run (step (step x b) b) xs)) (view (run (step x b) xs))
    ...   | no different = loss [] b xs different
    ...   | yes same = diagnose-after d x b xs (λ q →
      fail (subst (λ u → view (run (step x u) (after b xs))
                       ≡ view (run (step (step x u) b) xs)) (sym p) (q ∙ sym same)))

  diagnose : Discrete O → ∀ x xs →
    ((view (run x (compress xs)) ≡ view (run x xs)) → ⊥) → Loss x
  diagnose d x [] fail = Empty.rec (fail refl)
  diagnose d x (a ∷ xs) fail = diagnose-after d x a xs fail

module Exact {e s} (E : Type e) (eq : Discrete E) (State : Type s)
    (step : State → E → State) where
  module M = For E eq State step State (λ x → x)

  -- When a client can keep the actual state, a *path of states* at the
  -- first repeated input already transports every future continuation.
  Local : State → Type (ℓ-max e s)
  Local x = (past : List E) (a : E) → let y = step (M.run x past) a in step y a ≡ y

  from-cut : ∀ x → Local x → M.Sound x
  from-cut x h = M.sufficient x (λ past a xs → cong (λ y → M.run y xs) (h past a))

  to-cut : ∀ x → M.Sound x → Local x
  to-cut x h past a = M.necessary x h past a []
