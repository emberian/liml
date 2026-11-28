{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionLambdaInvariance where

open import Cubical.Foundations.Prelude hiding (Sub)
import ConversionLambda
import ConversionLambdaNormal
import ConversionLambdaPER

module For {ℓ} (Base : Type ℓ) (Constant : ConversionLambda.Over.Sort Base → Type ℓ) where
  open ConversionLambdaNormal.For Base Constant
  open ConversionLambdaPER.For Base Constant

  private
    variable
      Γ Δ Θ Ξ : Ctx
      A B : Sort

  GoodEnv : Env Γ Δ → Type ℓ
  GoodEnv {Γ = Γ} η = ∀ {A} (v : Var Γ A) → Good A (η v)

  RelEnv : Env Γ Δ → Env Γ Δ → Type ℓ
  RelEnv {Γ = Γ} η θ = ∀ {A} (v : Var Γ A) → Rel A (η v) (θ v)

  extend-good : (η : Env Γ Δ) → GoodEnv η → (a : Val Δ A) → Good A a →
    GoodEnv (extend η a)
  extend-good η gη a ga = splitVar (λ {C} v → Good C (extend η a v)) ga gη

  extend-rel : (η θ : Env Γ Δ) → RelEnv η θ → (a b : Val Δ A) → Rel A a b →
    RelEnv (extend η a) (extend θ b)
  extend-rel η θ e a b ab = splitVar (λ {C} v → Rel C (extend η a v) (extend θ b v)) ab e

  weaken-good : (r : Ren Δ Θ) (η : Env Γ Δ) → GoodEnv η → GoodEnv (weakenEnv r η)
  weaken-good r η gη {A} v = renGood A r (η v) (gη v)

  weaken-rel : (r : Ren Δ Θ) (η θ : Env Γ Δ) → RelEnv η θ →
    RelEnv (weakenEnv r η) (weakenEnv r θ)
  weaken-rel r η θ e {A} v = renRel A r (η v) (θ v) (e v)

  fresh-good : ∀ {Γ} → GoodEnv (fresh {Γ})
  fresh-good {A = A} v = reflectGood A (head v)

  -- Applying related functions to related arguments uses preservation of
  -- argument equality by the function at the right endpoint.
  app-resp : ∀ {Γ Δ A B} (f h : Val Γ (A ⇒ B)) (r : Ren Γ Δ) (a b : Val Δ A) →
    Good (A ⇒ B) h → Rel (A ⇒ B) f h → Good A a → Good A b → Rel A a b →
    Rel B (f r a) (h r b)
  app-resp {A = A} {B} f h r a b gh fh ga gb ab =
    relTrans B (f r a) (h r a) (h r b) (fh r a ga) (appCong gh r a b ga gb ab)

  -- Renaming a variable environment in two stages agrees with renaming once.
  -- Extending it with the argument of a lambda preserves this equality.
  compose-env : (r : Ren Δ Θ) (s : Ren Θ Ξ) (η : Env Γ Δ) →
    RelEnv (weakenEnv s (weakenEnv r η)) (weakenEnv (thenR r s) η)
  compose-env r s η {A} v = pathRel A _ _ (renComp A r s (η v))

  weaken-extend : (r : Ren Δ Θ) (s : Ren Θ Ξ) (η : Env Γ Δ) (a : Val Θ A) →
    RelEnv (weakenEnv s (extend (weakenEnv r η) a))
           (extend (weakenEnv (thenR r s) η) (renV {A = A} s a))
  weaken-extend {A = A} r s η a = splitVar
    (λ {C} v → Rel C (weakenEnv s (extend (weakenEnv r η) a) v)
                       (extend (weakenEnv (thenR r s) η) (renV {A = A} s a) v))
    (relRefl A _) (compose-env r s η)

  mutual
    eval-good : (t : Term Γ A) (η : Env Γ Δ) → GoodEnv η → Good A (eval t η)
    eval-good {A = A} (con c) η gη = reflectGood A (ncon c)
    eval-good (var v) η gη = gη v
    eval-good (app {A} f a) η gη = goodApp (eval-good f η gη) idR (eval a η) (eval-good a η gη)
    eval-good {Γ = Γ} {Δ = Δ} (lam {A} {B} b) η gη =
      goodFun keep congruent natural
      where
      keep : ∀ {Θ} (r : Ren Δ Θ) (a : Val Θ A) → Good A a →
        Good B (eval b (extend (weakenEnv r η) a))
      keep r a ga = eval-good b _ (extend-good (weakenEnv r η) (weaken-good r η gη) a ga)
      congruent : ∀ {Θ} (r : Ren Δ Θ) (a c : Val Θ A) → Good A a → Good A c → Rel A a c →
        Rel B (eval b (extend (weakenEnv r η) a)) (eval b (extend (weakenEnv r η) c))
      congruent r a c ga gc ac = eval-resp b _ _
        (extend-good (weakenEnv r η) (weaken-good r η gη) a ga)
        (extend-good (weakenEnv r η) (weaken-good r η gη) c gc)
        (extend-rel (weakenEnv r η) (weakenEnv r η) (λ {C} v → relRefl C _) a c ac)
      natural : ∀ {Θ Ξ} (r : Ren Δ Θ) (s : Ren Θ Ξ) (a : Val Θ A) → Good A a →
        Rel B (renV {A = B} s (eval b (extend (weakenEnv r η) a)))
              (eval b (extend (weakenEnv (thenR r s) η) (renV {A = A} s a)))
      natural r s a ga = relTrans B _ _ _
        (eval-natural b (extend (weakenEnv r η) a)
          (extend-good (weakenEnv r η) (weaken-good r η gη) a ga) s)
        (eval-resp b _ _
          (weaken-good s (extend (weakenEnv r η) a) (extend-good (weakenEnv r η) (weaken-good r η gη) a ga))
          (extend-good (weakenEnv (thenR r s) η) (weaken-good (thenR r s) η gη)
                       (renV {A = A} s a) (renGood A s a ga))
          (weaken-extend r s η a))

    eval-resp : (t : Term Γ A) (η θ : Env Γ Δ) → GoodEnv η → GoodEnv θ → RelEnv η θ →
      Rel A (eval t η) (eval t θ)
    eval-resp {A = A} (con c) η θ gη gθ e = relRefl A _
    eval-resp (var v) η θ gη gθ e = e v
    eval-resp (app f a) η θ gη gθ e = app-resp (eval f η) (eval f θ) idR (eval a η) (eval a θ)
      (eval-good f θ gθ) (eval-resp f η θ gη gθ e)
      (eval-good a η gη) (eval-good a θ gθ) (eval-resp a η θ gη gθ e)
    eval-resp (lam {A} b) η θ gη gθ e r a ga = eval-resp b _ _
      (extend-good (weakenEnv r η) (weaken-good r η gη) a ga)
      (extend-good (weakenEnv r θ) (weaken-good r θ gθ) a ga)
      (extend-rel (weakenEnv r η) (weakenEnv r θ) (weaken-rel r η θ e) a a (relRefl A a))

    eval-natural : (t : Term Γ A) (η : Env Γ Δ) → GoodEnv η → (r : Ren Δ Θ) →
      Rel A (renV {A = A} r (eval t η)) (eval t (weakenEnv r η))
    eval-natural {A = A} (con c) η gη r = pathRel A _ _ (reflectRen A r (ncon c))
    eval-natural (var v) η gη r = relRefl _ _
    eval-natural (lam {A} b) η gη r s a ga = eval-resp b _ _
      (extend-good (weakenEnv (thenR r s) η) (weaken-good (thenR r s) η gη) a ga)
      (extend-good (weakenEnv s (weakenEnv r η)) (weaken-good s (weakenEnv r η) (weaken-good r η gη)) a ga)
      (extend-rel _ _ (λ {C} v → relSym C _ _ (compose-env r s η v)) a a (relRefl A a))
    eval-natural {A = B} (app {A} f a) η gη r =
      relTrans B _ _ _
        (appNat (eval-good f η gη) idR r (eval a η) (eval-good a η gη))
        (app-resp (renV {A = A ⇒ B} r (eval f η)) (eval f (weakenEnv r η)) idR
          (renV {A = A} r (eval a η)) (eval a (weakenEnv r η))
          (eval-good f (weakenEnv r η) (weaken-good r η gη)) (eval-natural f η gη r)
          (renGood A r (eval a η) (eval-good a η gη))
          (eval-good a (weakenEnv r η) (weaken-good r η gη)) (eval-natural a η gη r))

  -- This strengthened statement handles the freshly bound variable and the
  -- previously bound variables of a lifted renaming independently.
  eval-renaming-env : (t : Term Γ A) (r : Ren Γ Δ) (η : Env Δ Θ) (θ : Env Γ Θ) →
    GoodEnv η → GoodEnv θ → (∀ {C} (v : Var Γ C) → Rel C (η (r v)) (θ v)) →
    Rel A (eval (rename r t) η) (eval t θ)
  eval-renaming-env {A = A} (con c) r η θ gη gθ e = relRefl A _
  eval-renaming-env (var v) r η θ gη gθ e = e v
  eval-renaming-env (app f a) r η θ gη gθ e =
    app-resp (eval (rename r f) η) (eval f θ) idR (eval (rename r a) η) (eval a θ)
      (eval-good f θ gθ) (eval-renaming-env f r η θ gη gθ e)
      (eval-good (rename r a) η gη) (eval-good a θ gθ) (eval-renaming-env a r η θ gη gθ e)
  eval-renaming-env {Γ = Γ} {Δ = Δ} (lam {A} b) r η θ gη gθ e {Ξ} s a ga =
    eval-renaming-env b (liftR r) (extend (weakenEnv s η) a) (extend (weakenEnv s θ) a)
      (extend-good (weakenEnv s η) (weaken-good s η gη) a ga)
      (extend-good (weakenEnv s θ) (weaken-good s θ gθ) a ga) lifted
    where
    lifted : ∀ {C} (v : Var (Γ ▻ A) C) →
      Rel C (extend (weakenEnv s η) a (liftR r v)) (extend (weakenEnv s θ) a v)
    lifted = splitVar
      (λ {C} v → Rel C (extend (weakenEnv s η) a (liftR r v)) (extend (weakenEnv s θ) a v))
      (relRefl A a) (λ {C} v → renRel C s (η (r v)) (θ v) (e v))

  eval-renaming : (t : Term Γ A) (r : Ren Γ Δ) (η : Env Δ Θ) → GoodEnv η →
    Rel A (eval (rename r t) η) (eval t (λ v → η (r v)))
  eval-renaming t r η gη = eval-renaming-env t r η (λ v → η (r v)) gη
    (λ v → gη (r v)) (λ {C} v → relRefl C (η (r v)))
