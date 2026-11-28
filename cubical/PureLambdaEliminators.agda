{-# OPTIONS --cubical --safe --guardedness #-}
module PureLambdaEliminators where

open import Cubical.Foundations.Prelude hiding (Sub)
open import PureLambdaNormal
open import PureLambdaEquations using (nf-invariant)
open import PureLambdaSoundness using (normalizes)
open import PureLambdaStability using (normal-stable)
open import PureLambdaStructure using (pointwise-subst)
open import PureLambdaSubstitutions
open import PureLambdaContextMaps public

private
  variable
    Γ Δ : Ctx
    A B : Ty

firstNf : Nf Γ (A ⊗ B) → Nf Γ A
firstNf p = fst (unrollNf p)

secondNf : Nf Γ (A ⊗ B) → Nf Γ B
secondNf p = snd (unrollNf p)

appNf : Nf Γ (A ⇒ B) → Nf Γ A → Nf Γ B
appNf f a = nf (app (embed f) (embed a))

instantiate : Nf (Γ ▻ A) B → Nf Γ A → Nf Γ B
instantiate b a = act (singleN a) b

nf-app : (f : Term Γ (A ⇒ B)) (a : Term Γ A) →
  nf (app f a) ≡ appNf (nf f) (nf a)
nf-app f a = nf-invariant (eq-app (normalizes f) (normalizes a))

nf-lam : (b : Term (Γ ▻ A) B) → nf (lam b) ≡ abs (nf b)
nf-lam b = nf-invariant (eq-lam (normalizes b)) ∙ normal-stable (abs (nf b))

nf-pair : (a : Term Γ A) (b : Term Γ B) → nf (pairT a b) ≡ pairN (nf a) (nf b)
nf-pair a b = refl

nf-first : (p : Term Γ (A ⊗ B)) → nf (firstT p) ≡ firstNf (nf p)
nf-first p = refl

nf-second : (p : Term Γ (A ⊗ B)) → nf (secondT p) ≡ secondNf (nf p)
nf-second p = refl

act-app : (σ : NSub Γ Δ) (f : Nf Γ (A ⇒ B)) (a : Nf Γ A) →
  act σ (appNf f a) ≡ appNf (act σ f) (act σ a)
act-app σ f a = act-normalize σ (app (embed f) (embed a)) ∙
  nf-app (substT (writeSub σ) (embed f)) (substT (writeSub σ) (embed a))

act-pair : (σ : NSub Γ Δ) (a : Nf Γ A) (b : Nf Γ B) →
  act σ (pairN a b) ≡ pairN (act σ a) (act σ b)
act-pair σ a b = refl

act-first : (σ : NSub Γ Δ) (p : Nf Γ (A ⊗ B)) →
  act σ (firstNf p) ≡ firstNf (act σ p)
act-first σ p =
  cong (act σ) (sym (cong firstNf (normal-stable p))) ∙
  act-normalize σ (firstT (embed p))

act-second : (σ : NSub Γ Δ) (p : Nf Γ (A ⊗ B)) →
  act σ (secondNf p) ≡ secondNf (act σ p)
act-second σ p =
  cong (act σ) (sym (cong secondNf (normal-stable p))) ∙
  act-normalize σ (secondT (embed p))

act-abs : (σ : NSub Γ Δ) (b : Nf (Γ ▻ A) B) →
  act σ (abs b) ≡ abs (act (liftN σ) b)
act-abs σ b = nf-lam (substT (liftS (writeSub σ)) (embed b)) ∙
  cong abs (sym (normalize-substitute (liftS (writeSub σ)) (embed b)) ∙
            cong (act (liftN σ)) (normal-stable b))

app-beta : (b : Nf (Γ ▻ A) B) (a : Nf Γ A) →
  appNf (abs b) a ≡ instantiate b a
app-beta b a = nf-invariant (eq-trans (eq-beta (embed b) (embed a))
  (pointwise-subst (single-source a) (embed b)))

pair-eta : (p : Nf Γ (A ⊗ B)) → p ≡ pairN (firstNf p) (secondNf p)
pair-eta p = sym (roll-unroll p)

app-eta : (f : Nf Γ (A ⇒ B)) →
  f ≡ abs (appNf (renNf wk f) (nf (var vz)))
app-eta f = sym (normal-stable f) ∙ nf-invariant (eq-eta (embed f)) ∙
  nf-lam (app (rename wk (embed f)) (var vz)) ∙
  cong abs (nf-app (rename wk (embed f)) (var vz) ∙
            cong (λ g → appNf g (nf (var vz)))
                 (normalize-rename wk (embed f) ∙ cong (renNf wk) (normal-stable f)))

-- The family of a dependent application can be instantiated before or
-- after a change of environment. Higher-order arguments and projected
-- variables use exactly the same equality.
act-instantiate : (σ : NSub Γ Δ) (b : Nf (Γ ▻ A) B) (a : Nf Γ A) →
  act σ (instantiate b a) ≡ instantiate (act (liftN σ) b) (act σ a)
act-instantiate σ b a = act-compose (singleN a) σ b ∙
  (λ i → act (substitution-square a σ i) b) ∙
  sym (act-compose (liftN σ) (singleN (act σ a)) b)
