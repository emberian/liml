{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeAnnotationTraversal where

open import Cubical.Foundations.Prelude hiding (Sub; lift)
import PureLambdaSyntax as L
import PureLambdaStructure as Ls
import GenerativeTelescope as G
import GenerativeTelescopeActions as Eq
open import GenerativeAnnotation

private variable
  Γ Δ : L.Ctx
  a b : L.Ty

-- Visiting the annotation on a discarded argument is part of the
-- traversal. All eliminators, ascriptions and dependent binder families
-- occur in the output in the same positions as in the original program.
module Walk (M : L.Ctx → L.Ctx → Type)
  (slot : ∀ {Γ Δ a} → M Γ Δ → L.Var Γ a → ExprCode Δ a)
  (under : ∀ {Γ Δ a} → M Γ Δ → M (Γ L.▻ a) (Δ L.▻ a)) where

  mutual
    form : M Γ Δ → FormCode Γ a → FormCode Δ a
    form m nameC = nameC
    form m (replyC k) = replyC (expr m k)
    form m (piC A B) = piC (form m A) (form (under m) B)
    form m (sigmaC A B) = sigmaC (form m A) (form (under m) B)

    expr : M Γ Δ → ExprCode Γ a → ExprCode Δ a
    expr m (varC v) = slot m v
    expr m (lamC A t) = lamC (form m A) (expr (under m) t)
    expr m (appC f x) = appC (expr m f) (expr m x)
    expr m (pairC B x y) = pairC (form (under m) B) (expr m x) (expr m y)
    expr m (firstC p) = firstC (expr m p)
    expr m (secondC p) = secondC (expr m p)
    expr m (asC t F) = asC (expr m t) (form m F)

  module Erasure
    (erase : ∀ {Γ Δ} → M Γ Δ → L.Sub Γ Δ)
    (variable-erases : ∀ {Γ Δ a} (m : M Γ Δ) (v : L.Var Γ a) → term (slot m v) ≡ erase m v)
    (binder-erases : ∀ {Γ Δ a} (m : M Γ Δ) →
      Ls.SubEq (erase (under {a = a} m)) (L.liftS (erase m))) where

    mutual
      form-erases : (m : M Γ Δ) (c : FormCode Γ a) → family (form m c) ≡ G.subTy (erase m) (family c)
      form-erases m nameC = refl
      form-erases m (replyC k) = cong G.reply (expr-erases m k)
      form-erases m (piC A B) = cong₂ G.pi (form-erases m A) (under-form m B)
      form-erases m (sigmaC A B) = cong₂ G.sigma (form-erases m A) (under-form m B)

      under-form : (m : M Γ Δ) (c : FormCode (Γ L.▻ a) b) →
        family (form (under m) c) ≡ G.subTy (L.liftS (erase m)) (family c)
      under-form m c = form-erases (under m) c ∙ Eq.sub-ext (binder-erases m) (family c)

      expr-erases : (m : M Γ Δ) (c : ExprCode Γ a) → term (expr m c) ≡ L.substT (erase m) (term c)
      expr-erases m (varC v) = variable-erases m v
      expr-erases m (lamC A t) = cong L.lam (expr-erases (under m) t ∙ Ls.subst-cong (binder-erases m) (term t))
      expr-erases m (appC f x) = cong₂ L.app (expr-erases m f) (expr-erases m x)
      expr-erases m (pairC B x y) = cong₂ L.pairT (expr-erases m x) (expr-erases m y)
      expr-erases m (firstC p) = cong L.firstT (expr-erases m p)
      expr-erases m (secondC p) = cong L.secondT (expr-erases m p)
      expr-erases m (asC t F) = expr-erases m t

module Ren = Walk (λ Γ Δ → L.Ren Γ Δ) (λ r v → varC (r v)) L.liftR

rename-erases : (r : L.Ren Γ Δ) (c : ExprCode Γ a) → term (Ren.expr r c) ≡ L.rename r (term c)
rename-erases r (varC v) = refl
rename-erases r (lamC A t) = cong L.lam (rename-erases (L.liftR r) t)
rename-erases r (appC f x) = cong₂ L.app (rename-erases r f) (rename-erases r x)
rename-erases r (pairC B x y) = cong₂ L.pairT (rename-erases r x) (rename-erases r y)
rename-erases r (firstC p) = cong L.firstT (rename-erases r p)
rename-erases r (secondC p) = cong L.secondT (rename-erases r p)
rename-erases r (asC t F) = rename-erases r t

Sub : L.Ctx → L.Ctx → Type
Sub Γ Δ = ∀ {a} → L.Var Γ a → ExprCode Δ a

lift : Sub Γ Δ → Sub (Γ L.▻ a) (Δ L.▻ a)
lift σ L.vz = varC L.vz
lift σ (L.vs v) = Ren.expr L.wk (σ v)

erase : Sub Γ Δ → L.Sub Γ Δ
erase σ v = term (σ v)

lift-erases : (σ : Sub Γ Δ) → Ls.SubEq (erase (lift {a = a} σ)) (L.liftS (erase σ))
lift-erases σ L.vz = refl
lift-erases σ (L.vs v) = rename-erases L.wk (σ v)

module Move = Walk Sub (λ σ v → σ v) lift
module Erases = Move.Erasure (λ σ v → erase σ v) (λ σ v → refl) lift-erases

asSub : L.Ren Γ Δ → L.Sub Γ Δ
asSub r v = L.var (r v)

rename-binder : (r : L.Ren Γ Δ) → Ls.SubEq (asSub (L.liftR {A = a} r)) (L.liftS (asSub r))
rename-binder r L.vz = refl
rename-binder r (L.vs v) = refl

module RenErases = Ren.Erasure asSub (λ _ _ → refl) rename-binder

as-renaming : (r : L.Ren Γ Δ) (A : G.Ty Γ a) → G.subTy (asSub r) A ≡ G.renTy r A
as-renaming r A = sym (Eq.sub-ren r L.idS A) ∙ Eq.sub-id (G.renTy r A)
