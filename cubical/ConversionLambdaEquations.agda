{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionLambdaEquations where

open import Cubical.Foundations.Prelude hiding (Sub)
import ConversionLambda
import ConversionLambdaNormal
import ConversionLambdaPER
import ConversionLambdaInvariance

module For {ℓ} (Base : Type ℓ) (Constant : ConversionLambda.Over.Sort Base → Type ℓ) where
  open ConversionLambdaNormal.For Base Constant
  open ConversionLambdaPER.For Base Constant
  open ConversionLambdaInvariance.For Base Constant

  private
    variable
      Γ Δ Θ Ξ : Ctx
      A B C : Sort

  -- A substitution may be compared with any pointwise related environment.
  -- This strength is needed under lambda. The old variables there are both
  -- syntactically weakened (liftS) and transported to the new semantic world.
  eval-substitution : (t : Term Γ A) (σ : Sub Γ Δ)
    (η : Env Δ Θ) (θ : Env Γ Θ) → GoodEnv η → GoodEnv θ
    → (∀ {C} (v : Var Γ C) → Rel C (eval (σ v) η) (θ v))
    → Rel A (eval (substT σ t) η) (eval t θ)
  eval-substitution {A = A} (con c) σ η θ gη gθ h = relRefl A _
  eval-substitution (var v) σ η θ gη gθ h = h v
  eval-substitution (app f a) σ η θ gη gθ h =
    app-resp (eval (substT σ f) η) (eval f θ) idR (eval (substT σ a) η) (eval a θ)
      (eval-good f θ gθ) (eval-substitution f σ η θ gη gθ h)
      (eval-good (substT σ a) η gη) (eval-good a θ gθ) (eval-substitution a σ η θ gη gθ h)
  eval-substitution {Γ = Γ} (lam {A} b) σ η θ gη gθ h {Ξ} r a ga =
    eval-substitution b (liftS σ) η' θ' gη' gθ' lifted
    where
      η' = extend (weakenEnv r η) a
      θ' = extend (weakenEnv r θ) a
      gη' = extend-good (weakenEnv r η) (weaken-good r η gη) a ga
      gθ' = extend-good (weakenEnv r θ) (weaken-good r θ gθ) a ga
      lifted : ∀ {C} (v : Var (Γ ▻ A) C) → Rel C (eval (liftS σ v) η') (θ' v)
      lifted = splitVar (λ {C} v → Rel C (eval (liftS σ v) η') (θ' v)) (relRefl A a)
        λ {C} v → relTrans C _ _ _ (eval-renaming (σ v) wk η' gη')
          (relTrans C _ _ _ (relSym C _ _ (eval-natural (σ v) η gη r))
            (renRel C r (eval (σ v) η) (θ v) (h v)))

  -- All constructor-generated equations preserve evaluation in every computable
  -- environment, including open equations at higher types.
  equations-valid : {t u : Term Γ A} → t ≈ u
    → (η : Env Γ Δ) → GoodEnv η → Rel A (eval t η) (eval u η)
  equations-valid {A = A} {t = t} eq-refl η gη = relRefl A (eval t η)
  equations-valid {A = A} (eq-sym e) η gη = relSym A _ _ (equations-valid e η gη)
  equations-valid {A = A} (eq-trans e d) η gη =
    relTrans A _ _ _ (equations-valid e η gη) (equations-valid d η gη)
  equations-valid (eq-lam e) η gη r a ga =
    equations-valid e (extend (weakenEnv r η) a)
      (extend-good (weakenEnv r η) (weaken-good r η gη) a ga)
  equations-valid (eq-app {f = f} {h = g} {a = a} {b = b} e d) η gη =
    app-resp (eval f η) (eval g η) idR (eval a η) (eval b η)
      (eval-good g η gη) (equations-valid e η gη)
      (eval-good a η gη) (eval-good b η gη) (equations-valid d η gη)
  equations-valid {Γ = Γ} (eq-beta {A} {B} b a) η gη =
    relSym B _ _ (eval-substitution b (single a) η θ gη gθ matches)
    where
      θ = extend (weakenEnv idR η) (eval a η)
      gθ = extend-good (weakenEnv idR η) (weaken-good idR η gη) (eval a η)
        (eval-good a η gη)
      matches : ∀ {C} (v : Var (Γ ▻ A) C) → Rel C (eval (single a v) η) (θ v)
      matches = splitVar (λ {C} v → Rel C (eval (single a v) η) (θ v))
        (relRefl A (eval a η)) (λ {C} v → pathRel C _ _ (sym (renId C (η v))))
  equations-valid (eq-eta {A} {B} f) η gη r a ga =
    relTrans B _ _ _
      (eval-natural f η gη r idR a ga)
      (relSym B _ _ (eval-renaming f wk η' gη' idR a ga))
    where
      η' = extend (weakenEnv r η) a
      gη' = extend-good (weakenEnv r η) (weaken-good r η gη) a ga

  nf-invariant : {t u : Term Γ A} → t ≈ u → nf t ≡ nf u
  nf-invariant {A = A} {t = t} {u = u} e =
    quoteRel A (eval t fresh) (eval u fresh)
      (eval-good t fresh fresh-good) (eval-good u fresh fresh-good)
      (equations-valid e fresh fresh-good)

  -- A path of terms can itself be used as an equational certificate.
  -- Readback of that certificate computes the path induced by nf, which
  -- matters when the path varies a higher constant under a binder.
  path-equation : {t u : Term Γ A} → t ≡ u → t ≈ u
  path-equation {t = t} p = subst (t ≈_) p eq-refl

  path-readback : {t u : Term Γ A} (p : t ≡ u) →
    nf-invariant (path-equation p) ≡ cong nf p
  path-readback {A = A} {t = t} = J
    (λ u p → nf-invariant (path-equation p) ≡ cong nf p)
    (cong (nf-invariant {t = t} {u = t}) (substRefl {B = t ≈_} eq-refl)
      ∙ quote-reflexive A (eval t fresh) (eval-good t fresh fresh-good))
