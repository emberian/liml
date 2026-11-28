{-# OPTIONS --cubical --safe --guardedness #-}
module PureLambdaStructure where

open import Cubical.Foundations.Prelude hiding (Sub)
open import PureLambdaSyntax

private
  variable
    Γ Δ Θ : Ctx
    A B : Ty

RenEq : Ren Γ Δ → Ren Γ Δ → Type
RenEq {Γ = Γ} r s = ∀ {A} (v : Var Γ A) → r v ≡ s v

SubEq : Sub Γ Δ → Sub Γ Δ → Type
SubEq {Γ = Γ} θ τ = ∀ {A} (v : Var Γ A) → θ v ≡ τ v

lift-ren-eq : {r s : Ren Γ Δ} → RenEq r s → RenEq (liftR {A = A} r) (liftR s)
lift-ren-eq h vz = refl
lift-ren-eq h (vs v) = cong vs (h v)

ren-cong : {r s : Ren Γ Δ} → RenEq r s → (t : Term Γ A) → rename r t ≡ rename s t
ren-cong h (var v) = cong var (h v)
ren-cong h (lam b) = cong lam (ren-cong (lift-ren-eq h) b)
ren-cong h (app f a) = cong₂ app (ren-cong h f) (ren-cong h a)
ren-cong h (pairT a b) = cong₂ pairT (ren-cong h a) (ren-cong h b)
ren-cong h (firstT p) = cong firstT (ren-cong h p)
ren-cong h (secondT p) = cong secondT (ren-cong h p)

lift-id : RenEq (liftR {Γ = Γ} {A = A} idR) idR
lift-id vz = refl
lift-id (vs v) = refl

rename-id : (t : Term Γ A) → rename idR t ≡ t
rename-id (var v) = refl
rename-id (lam b) = cong lam (ren-cong lift-id b ∙ rename-id b)
rename-id (app f a) = cong₂ app (rename-id f) (rename-id a)
rename-id (pairT a b) = cong₂ pairT (rename-id a) (rename-id b)
rename-id (firstT p) = cong firstT (rename-id p)
rename-id (secondT p) = cong secondT (rename-id p)

lift-comp : (r : Ren Γ Δ) (s : Ren Δ Θ) →
  RenEq (thenR (liftR {A = A} r) (liftR s)) (liftR (thenR r s))
lift-comp r s vz = refl
lift-comp r s (vs v) = refl

rename-comp : (r : Ren Γ Δ) (s : Ren Δ Θ) (t : Term Γ A) →
  rename s (rename r t) ≡ rename (thenR r s) t
rename-comp r s (var v) = refl
rename-comp r s (lam b) = cong lam
  (rename-comp (liftR r) (liftR s) b ∙ ren-cong (lift-comp r s) b)
rename-comp r s (app f a) = cong₂ app (rename-comp r s f) (rename-comp r s a)
rename-comp r s (pairT a b) = cong₂ pairT (rename-comp r s a) (rename-comp r s b)
rename-comp r s (firstT p) = cong firstT (rename-comp r s p)
rename-comp r s (secondT p) = cong secondT (rename-comp r s p)

wk-natural : (r : Ren Γ Δ) (t : Term Γ B) →
  rename (liftR {A = A} r) (rename wk t) ≡ rename wk (rename r t)
wk-natural r t = rename-comp wk (liftR r) t ∙ sym (rename-comp r wk t)

lift-sub-eq : {θ τ : Sub Γ Δ} → SubEq θ τ → SubEq (liftS {A = A} θ) (liftS τ)
lift-sub-eq h vz = refl
lift-sub-eq h (vs v) = cong (rename wk) (h v)

subst-cong : {θ τ : Sub Γ Δ} → SubEq θ τ → (t : Term Γ A) → substT θ t ≡ substT τ t
subst-cong h (var v) = h v
subst-cong h (lam b) = cong lam (subst-cong (lift-sub-eq h) b)
subst-cong h (app f a) = cong₂ app (subst-cong h f) (subst-cong h a)
subst-cong h (pairT a b) = cong₂ pairT (subst-cong h a) (subst-cong h b)
subst-cong h (firstT p) = cong firstT (subst-cong h p)
subst-cong h (secondT p) = cong secondT (subst-cong h p)

lift-idS : SubEq (liftS {Γ = Γ} {A = A} idS) idS
lift-idS vz = refl
lift-idS (vs v) = refl

subst-id : (t : Term Γ A) → substT idS t ≡ t
subst-id (var v) = refl
subst-id (lam b) = cong lam (subst-cong lift-idS b ∙ subst-id b)
subst-id (app f a) = cong₂ app (subst-id f) (subst-id a)
subst-id (pairT a b) = cong₂ pairT (subst-id a) (subst-id b)
subst-id (firstT p) = cong firstT (subst-id p)
subst-id (secondT p) = cong secondT (subst-id p)

lift-ren-sub : (θ : Sub Γ Δ) (r : Ren Δ Θ) →
  SubEq (λ v → rename (liftR {A = A} r) (liftS θ v)) (liftS (λ v → rename r (θ v)))
lift-ren-sub θ r vz = refl
lift-ren-sub θ r (vs v) = wk-natural r (θ v)

rename-subst : (θ : Sub Γ Δ) (r : Ren Δ Θ) (t : Term Γ A) →
  rename r (substT θ t) ≡ substT (λ v → rename r (θ v)) t
rename-subst θ r (var v) = refl
rename-subst θ r (lam b) = cong lam
  (rename-subst (liftS θ) (liftR r) b ∙ subst-cong (lift-ren-sub θ r) b)
rename-subst θ r (app f a) = cong₂ app (rename-subst θ r f) (rename-subst θ r a)
rename-subst θ r (pairT a b) = cong₂ pairT (rename-subst θ r a) (rename-subst θ r b)
rename-subst θ r (firstT p) = cong firstT (rename-subst θ r p)
rename-subst θ r (secondT p) = cong secondT (rename-subst θ r p)

lift-sub-ren : (r : Ren Γ Δ) (θ : Sub Δ Θ) →
  SubEq (λ v → liftS θ (liftR {A = A} r v)) (liftS (λ v → θ (r v)))
lift-sub-ren r θ vz = refl
lift-sub-ren r θ (vs v) = refl

subst-rename : (r : Ren Γ Δ) (θ : Sub Δ Θ) (t : Term Γ A) →
  substT θ (rename r t) ≡ substT (λ v → θ (r v)) t
subst-rename r θ (var v) = refl
subst-rename r θ (lam b) = cong lam
  (subst-rename (liftR r) (liftS θ) b ∙ subst-cong (lift-sub-ren r θ) b)
subst-rename r θ (app f a) = cong₂ app (subst-rename r θ f) (subst-rename r θ a)
subst-rename r θ (pairT a b) = cong₂ pairT (subst-rename r θ a) (subst-rename r θ b)
subst-rename r θ (firstT p) = cong firstT (subst-rename r θ p)
subst-rename r θ (secondT p) = cong secondT (subst-rename r θ p)

lift-sub-comp : (θ : Sub Γ Δ) (τ : Sub Δ Θ) →
  SubEq (λ v → substT (liftS {A = A} τ) (liftS θ v)) (liftS (λ v → substT τ (θ v)))
lift-sub-comp θ τ vz = refl
lift-sub-comp θ τ (vs v) = subst-rename wk (liftS τ) (θ v) ∙ sym (rename-subst τ wk (θ v))

subst-comp : (θ : Sub Γ Δ) (τ : Sub Δ Θ) (t : Term Γ A) →
  substT τ (substT θ t) ≡ substT (λ v → substT τ (θ v)) t
subst-comp θ τ (var v) = refl
subst-comp θ τ (lam b) = cong lam
  (subst-comp (liftS θ) (liftS τ) b ∙ subst-cong (lift-sub-comp θ τ) b)
subst-comp θ τ (app f a) = cong₂ app (subst-comp θ τ f) (subst-comp θ τ a)
subst-comp θ τ (pairT a b) = cong₂ pairT (subst-comp θ τ a) (subst-comp θ τ b)
subst-comp θ τ (firstT p) = cong firstT (subst-comp θ τ p)
subst-comp θ τ (secondT p) = cong secondT (subst-comp θ τ p)

under-beta-var : (θ : Sub Γ Δ) (a : Term Δ A) →
  SubEq (λ v → substT (single a) (liftS θ v)) (extendS θ a)
under-beta-var θ a vz = refl
under-beta-var θ a (vs v) = subst-rename wk (single a) (θ v) ∙ subst-id (θ v)

under-beta : (θ : Sub Γ Δ) (a : Term Δ A) (b : Term (Γ ▻ A) B) →
  substT (single a) (substT (liftS θ) b) ≡ substT (extendS θ a) b
under-beta θ a b = subst-comp (liftS θ) (single a) b ∙ subst-cong (under-beta-var θ a) b

ren-single-var : (r : Ren Γ Δ) (a : Term Γ A) →
  SubEq (λ v → single (rename r a) (liftR r v)) (λ v → rename r (single a v))
ren-single-var r a vz = refl
ren-single-var r a (vs v) = refl

ren-beta : (r : Ren Γ Δ) (a : Term Γ A) (b : Term (Γ ▻ A) B) →
  substT (single (rename r a)) (rename (liftR r) b) ≡ rename r (substT (single a) b)
ren-beta r a b = subst-rename (liftR r) (single (rename r a)) b
  ∙ subst-cong (ren-single-var r a) b ∙ sym (rename-subst (single a) r b)

eq-path : {t u : Term Γ A} → t ≡ u → t ≈ u
eq-path {t = t} p = subst (t ≈_) p eq-refl

rename-eq : (r : Ren Γ Δ) {t u : Term Γ A} → t ≈ u → rename r t ≈ rename r u
rename-eq r eq-refl = eq-refl
rename-eq r (eq-sym e) = eq-sym (rename-eq r e)
rename-eq r (eq-trans d e) = eq-trans (rename-eq r d) (rename-eq r e)
rename-eq r (eq-lam e) = eq-lam (rename-eq (liftR r) e)
rename-eq r (eq-app d e) = eq-app (rename-eq r d) (rename-eq r e)
rename-eq r (eq-pair d e) = eq-pair (rename-eq r d) (rename-eq r e)
rename-eq r (eq-first e) = eq-first (rename-eq r e)
rename-eq r (eq-second e) = eq-second (rename-eq r e)
rename-eq r (eq-beta-first a b) = eq-beta-first (rename r a) (rename r b)
rename-eq r (eq-beta-second a b) = eq-beta-second (rename r a) (rename r b)
rename-eq r (eq-eta-pair p) = eq-eta-pair (rename r p)
rename-eq r (eq-beta b a) = eq-trans (eq-beta (rename (liftR r) b) (rename r a))
  (eq-path (ren-beta r a b))
rename-eq r (eq-eta f) = eq-trans (eq-eta (rename r f))
  (eq-lam (eq-app (eq-path (sym (wk-natural r f))) eq-refl))

subst-single-var : (θ : Sub Γ Δ) (a : Term Γ A) →
  SubEq (extendS θ (substT θ a)) (λ v → substT θ (single a v))
subst-single-var θ a vz = refl
subst-single-var θ a (vs v) = refl

subst-beta : (θ : Sub Γ Δ) (a : Term Γ A) (b : Term (Γ ▻ A) B) →
  substT (single (substT θ a)) (substT (liftS θ) b) ≡ substT θ (substT (single a) b)
subst-beta θ a b = under-beta θ (substT θ a) b
  ∙ subst-cong (subst-single-var θ a) b ∙ sym (subst-comp (single a) θ b)

subst-wk : (θ : Sub Γ Δ) (f : Term Γ B) →
  substT (liftS {A = A} θ) (rename wk f) ≡ rename wk (substT θ f)
subst-wk θ f = subst-rename wk (liftS θ) f ∙ sym (rename-subst θ wk f)

subst-eq : (θ : Sub Γ Δ) {t u : Term Γ A} → t ≈ u → substT θ t ≈ substT θ u
subst-eq θ eq-refl = eq-refl
subst-eq θ (eq-sym e) = eq-sym (subst-eq θ e)
subst-eq θ (eq-trans d e) = eq-trans (subst-eq θ d) (subst-eq θ e)
subst-eq θ (eq-lam e) = eq-lam (subst-eq (liftS θ) e)
subst-eq θ (eq-app d e) = eq-app (subst-eq θ d) (subst-eq θ e)
subst-eq θ (eq-pair d e) = eq-pair (subst-eq θ d) (subst-eq θ e)
subst-eq θ (eq-first e) = eq-first (subst-eq θ e)
subst-eq θ (eq-second e) = eq-second (subst-eq θ e)
subst-eq θ (eq-beta-first a b) = eq-beta-first (substT θ a) (substT θ b)
subst-eq θ (eq-beta-second a b) = eq-beta-second (substT θ a) (substT θ b)
subst-eq θ (eq-eta-pair p) = eq-eta-pair (substT θ p)
subst-eq θ (eq-beta b a) = eq-trans (eq-beta (substT (liftS θ) b) (substT θ a))
  (eq-path (subst-beta θ a b))
subst-eq θ (eq-eta f) = eq-trans (eq-eta (substT θ f))
  (eq-lam (eq-app (eq-path (sym (subst-wk θ f))) eq-refl))

-- Simultaneously substitute convertible open terms for all the variables.
pointwise-subst : {θ τ : Sub Γ Δ} → (∀ {C} (v : Var Γ C) → θ v ≈ τ v) →
  (t : Term Γ A) → substT θ t ≈ substT τ t
pointwise-subst h (var v) = h v
pointwise-subst {θ = θ} {τ} h (lam b) = eq-lam (pointwise-subst lift-h b)
  where
    lift-h : ∀ {C} (v : Var _ C) → liftS θ v ≈ liftS τ v
    lift-h vz = eq-refl
    lift-h (vs v) = rename-eq wk (h v)
pointwise-subst h (app f a) = eq-app (pointwise-subst h f) (pointwise-subst h a)
pointwise-subst h (pairT a b) = eq-pair (pointwise-subst h a) (pointwise-subst h b)
pointwise-subst h (firstT p) = eq-first (pointwise-subst h p)
pointwise-subst h (secondT p) = eq-second (pointwise-subst h p)

mixed-beta : (θ : Sub Γ Δ) (r : Ren Δ Θ) (a : Term Θ A) (b : Term (Γ ▻ A) B) →
  substT (single a) (rename (liftR r) (substT (liftS θ) b)) ≡
  substT (extendS (λ k → rename r (θ k)) a) b
mixed-beta θ r a b = cong (substT (single a))
  (rename-subst (liftS θ) (liftR r) b ∙ subst-cong (lift-ren-sub θ r) b)
  ∙ under-beta (λ k → rename r (θ k)) a b
