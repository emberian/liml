{-# OPTIONS --cubical --safe --guardedness #-}
module PureLambdaEquations where

open import Cubical.Foundations.Prelude hiding (Sub)
open import PureLambdaNormal
open import PureLambdaPER
open import PureLambdaInvariance

private
  variable
    Γ Δ Θ Ξ : Ctx
    A B C : Ty

-- A substitution may be compared with any pointwise related environment.
-- This strength is needed under lambda. The old variables there are both
-- syntactically weakened (liftS) and transported to the new semantic world.
eval-substitution : (t : Term Γ A) (σ : Sub Γ Δ)
  (η : Env Δ Θ) (θ : Env Γ Θ) → GoodEnv η → GoodEnv θ
  → (∀ {C} (v : Var Γ C) → Rel C (eval (σ v) η) (θ v))
  → Rel A (eval (substT σ t) η) (eval t θ)
eval-substitution (var v) σ η θ gη gθ h = h v
eval-substitution (pairT t u) σ η θ gη gθ h =
  eval-substitution t σ η θ gη gθ h , eval-substitution u σ η θ gη gθ h
eval-substitution (firstT t) σ η θ gη gθ h = fst (eval-substitution t σ η θ gη gθ h)
eval-substitution (secondT t) σ η θ gη gθ h = snd (eval-substitution t σ η θ gη gθ h)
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
    lifted vz = relRefl A a
    lifted {C} (vs v) =
      relTrans C _ _ _ (eval-renaming (σ v) wk η' gη')
        (relTrans C _ _ _
          (relSym C _ _ (eval-natural (σ v) η gη r))
          (renRel C r (eval (σ v) η) (θ v) (h v)))

-- All constructor-generated equations preserve evaluation in every computable
-- environment, including open equations at higher types.
equations-valid : {t u : Term Γ A} → t ≈ u
  → (η : Env Γ Δ) → GoodEnv η → Rel A (eval t η) (eval u η)
equations-valid {A = A} {t = t} eq-refl η gη = relRefl A (eval t η)
equations-valid {A = A} (eq-sym e) η gη = relSym A _ _ (equations-valid e η gη)
equations-valid {A = A} (eq-trans e d) η gη =
  relTrans A _ _ _ (equations-valid e η gη) (equations-valid d η gη)
equations-valid (eq-pair e d) η gη = equations-valid e η gη , equations-valid d η gη
equations-valid (eq-first e) η gη = fst (equations-valid e η gη)
equations-valid (eq-second e) η gη = snd (equations-valid e η gη)
equations-valid {A = A} (eq-beta-first t u) η gη = relRefl A (eval t η)
equations-valid {A = B} (eq-beta-second t u) η gη = relRefl B (eval u η)
equations-valid (eq-eta-pair {A} {B} t) η gη =
  relRefl A (fst (eval t η)) , relRefl B (snd (eval t η))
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
    matches vz = relRefl A (eval a η)
    matches {C} (vs v) = pathRel C _ _ (sym (renId C (η v)))
equations-valid (eq-eta {A} {B} f) η gη r a ga =
  relTrans B _ _ _
    (eval-natural f η gη r idR a ga)
    (relSym B _ _ (eval-renaming f wk η' gη' idR a ga))
  where
    η' = extend (weakenEnv r η) a
    gη' = extend-good (weakenEnv r η) (weaken-good r η gη) a ga

-- Two observations suffice even for open products with function components.
pair-extensionality : {t u : Term Γ (A ⊗ B)} →
  firstT t ≈ firstT u → secondT t ≈ secondT u → t ≈ u
pair-extensionality {t = t} {u = u} first second =
  eq-trans (eq-eta-pair t) (eq-trans (eq-pair first second) (eq-sym (eq-eta-pair u)))

nf-invariant : {t u : Term Γ A} → t ≈ u → nf t ≡ nf u
nf-invariant {A = A} {t = t} {u = u} e =
  quoteRel A (eval t fresh) (eval u fresh)
    (eval-good t fresh fresh-good) (eval-good u fresh fresh-good)
    (equations-valid e fresh fresh-good)
