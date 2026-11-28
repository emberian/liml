{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionLambdaStructure where

open import Cubical.Foundations.Prelude hiding (Sub)
import ConversionLambda
import ConversionLambdaNfRenaming

module For {ℓ} (Base : Type ℓ) (Constant : ConversionLambda.Over.Sort Base → Type ℓ) where
  open ConversionLambda.Over Base
  open Language Constant
  open ConversionLambdaNfRenaming.For Base Constant using (RenEq; renPath)
    renaming (liftId to lift-id; liftComp to lift-comp)

  private
    variable
      Γ Δ Θ : Ctx
      A B : Sort

  SubEq : Sub Γ Δ → Sub Γ Δ → Type ℓ
  SubEq {Γ = Γ} θ τ = ∀ {A} (v : Var Γ A) → θ v ≡ τ v

  ren-cong : {r s : Ren Γ Δ} → RenEq r s → (t : Term Γ A) → rename r t ≡ rename s t
  ren-cong {r = r} {s} h t i = rename (renPath r s h i) t

  rename-id : (t : Term Γ A) → rename idR t ≡ t
  rename-id (var v) = refl
  rename-id (con c) = refl
  rename-id (lam b) = cong lam (ren-cong lift-id b ∙ rename-id b)
  rename-id (app f a) = cong₂ app (rename-id f) (rename-id a)

  rename-comp : (r : Ren Γ Δ) (s : Ren Δ Θ) (t : Term Γ A) →
    rename s (rename r t) ≡ rename (thenR r s) t
  rename-comp r s (var v) = refl
  rename-comp r s (con c) = refl
  rename-comp r s (lam b) = cong lam
    (rename-comp (liftR r) (liftR s) b ∙ ren-cong (lift-comp r s) b)
  rename-comp r s (app f a) = cong₂ app (rename-comp r s f) (rename-comp r s a)

  wk-natural : (r : Ren Γ Δ) (t : Term Γ B) →
    rename (liftR {A = A} r) (rename wk t) ≡ rename wk (rename r t)
  wk-natural r t = rename-comp wk (liftR r) t ∙ sym (rename-comp r wk t)

  subst-cong : {θ τ : Sub Γ Δ} → SubEq θ τ → (t : Term Γ A) → substT θ t ≡ substT τ t
  subst-cong h t i = substT (λ v → h v i) t

  lift-idS : SubEq (liftS {Γ = Γ} {A = A} idS) idS
  lift-idS {A = A} = splitVar (λ v → liftS {A = A} idS v ≡ var v) refl (λ v → refl)

  subst-id : (t : Term Γ A) → substT idS t ≡ t
  subst-id (var v) = refl
  subst-id (con c) = refl
  subst-id (lam b) = cong lam (subst-cong lift-idS b ∙ subst-id b)
  subst-id (app f a) = cong₂ app (subst-id f) (subst-id a)

  lift-ren-sub : (θ : Sub Γ Δ) (r : Ren Δ Θ) →
    SubEq (λ v → rename (liftR {A = A} r) (liftS θ v)) (liftS (λ v → rename r (θ v)))
  lift-ren-sub {A = A} θ r = splitVar
    (λ v → rename (liftR {A = A} r) (liftS θ v) ≡ liftS (λ v → rename r (θ v)) v) refl (λ v → wk-natural r (θ v))

  rename-subst : (θ : Sub Γ Δ) (r : Ren Δ Θ) (t : Term Γ A) →
    rename r (substT θ t) ≡ substT (λ v → rename r (θ v)) t
  rename-subst θ r (var v) = refl
  rename-subst θ r (con c) = refl
  rename-subst θ r (lam b) = cong lam
    (rename-subst (liftS θ) (liftR r) b ∙ subst-cong (lift-ren-sub θ r) b)
  rename-subst θ r (app f a) = cong₂ app (rename-subst θ r f) (rename-subst θ r a)

  lift-sub-ren : (r : Ren Γ Δ) (θ : Sub Δ Θ) →
    SubEq (λ v → liftS θ (liftR {A = A} r v)) (liftS (λ v → θ (r v)))
  lift-sub-ren {A = A} r θ = splitVar
    (λ v → liftS θ (liftR {A = A} r v) ≡ liftS (λ v → θ (r v)) v) refl (λ v → refl)

  subst-rename : (r : Ren Γ Δ) (θ : Sub Δ Θ) (t : Term Γ A) →
    substT θ (rename r t) ≡ substT (λ v → θ (r v)) t
  subst-rename r θ (var v) = refl
  subst-rename r θ (con c) = refl
  subst-rename r θ (lam b) = cong lam
    (subst-rename (liftR r) (liftS θ) b ∙ subst-cong (lift-sub-ren r θ) b)
  subst-rename r θ (app f a) = cong₂ app (subst-rename r θ f) (subst-rename r θ a)

  lift-sub-comp : (θ : Sub Γ Δ) (τ : Sub Δ Θ) →
    SubEq (λ v → substT (liftS {A = A} τ) (liftS θ v)) (liftS (λ v → substT τ (θ v)))
  lift-sub-comp {A = A} θ τ = splitVar
    (λ v → substT (liftS {A = A} τ) (liftS θ v) ≡ liftS (λ v → substT τ (θ v)) v) refl (λ v → subst-rename wk (liftS τ) (θ v) ∙ sym (rename-subst τ wk (θ v)))

  subst-comp : (θ : Sub Γ Δ) (τ : Sub Δ Θ) (t : Term Γ A) →
    substT τ (substT θ t) ≡ substT (λ v → substT τ (θ v)) t
  subst-comp θ τ (var v) = refl
  subst-comp θ τ (con c) = refl
  subst-comp θ τ (lam b) = cong lam
    (subst-comp (liftS θ) (liftS τ) b ∙ subst-cong (lift-sub-comp θ τ) b)
  subst-comp θ τ (app f a) = cong₂ app (subst-comp θ τ f) (subst-comp θ τ a)

  under-beta-var : (θ : Sub Γ Δ) (a : Term Δ A) →
    SubEq (λ v → substT (single a) (liftS θ v)) (extendS θ a)
  under-beta-var θ a = splitVar
    (λ v → substT (single a) (liftS θ v) ≡ extendS θ a v) refl (λ v → subst-rename wk (single a) (θ v) ∙ subst-id (θ v))

  under-beta : (θ : Sub Γ Δ) (a : Term Δ A) (b : Term (Γ ▻ A) B) →
    substT (single a) (substT (liftS θ) b) ≡ substT (extendS θ a) b
  under-beta θ a b = subst-comp (liftS θ) (single a) b ∙ subst-cong (under-beta-var θ a) b

  ren-single-var : (r : Ren Γ Δ) (a : Term Γ A) →
    SubEq (λ v → single (rename r a) (liftR r v)) (λ v → rename r (single a v))
  ren-single-var r a = splitVar
    (λ v → single (rename r a) (liftR r v) ≡ rename r (single a v)) refl (λ v → refl)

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
  rename-eq r (eq-beta b a) = eq-trans (eq-beta (rename (liftR r) b) (rename r a))
    (eq-path (ren-beta r a b))
  rename-eq r (eq-eta f) = eq-trans (eq-eta (rename r f))
    (eq-lam (eq-app (eq-path (sym (wk-natural r f))) eq-refl))

  subst-single-var : (θ : Sub Γ Δ) (a : Term Γ A) →
    SubEq (extendS θ (substT θ a)) (λ v → substT θ (single a v))
  subst-single-var θ a = splitVar
    (λ v → extendS θ (substT θ a) v ≡ substT θ (single a v)) refl (λ v → refl)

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
  subst-eq θ (eq-beta b a) = eq-trans (eq-beta (substT (liftS θ) b) (substT θ a))
    (eq-path (subst-beta θ a b))
  subst-eq θ (eq-eta f) = eq-trans (eq-eta (substT θ f))
    (eq-lam (eq-app (eq-path (sym (subst-wk θ f))) eq-refl))

  -- Simultaneously substitute convertible open terms for all the variables.
  pointwise-subst : {θ τ : Sub Γ Δ} → (∀ {C} (v : Var Γ C) → θ v ≈ τ v) →
    (t : Term Γ A) → substT θ t ≈ substT τ t
  pointwise-subst h (var v) = h v
  pointwise-subst h (con c) = eq-refl
  pointwise-subst {θ = θ} {τ} h (lam b) = eq-lam (pointwise-subst lift-h b)
    where
      lift-h : ∀ {C} (v : Var _ C) → liftS θ v ≈ liftS τ v
      lift-h = splitVar (λ v → liftS θ v ≈ liftS τ v) eq-refl (λ v → rename-eq wk (h v))
  pointwise-subst h (app f a) = eq-app (pointwise-subst h f) (pointwise-subst h a)

  mixed-beta : (θ : Sub Γ Δ) (r : Ren Δ Θ) (a : Term Θ A) (b : Term (Γ ▻ A) B) →
    substT (single a) (rename (liftR r) (substT (liftS θ) b)) ≡
    substT (extendS (λ k → rename r (θ k)) a) b
  mixed-beta θ r a b = cong (substT (single a))
    (rename-subst (liftS θ) (liftR r) b ∙ subst-cong (lift-ren-sub θ r) b)
    ∙ under-beta (λ k → rename r (θ k)) a b
