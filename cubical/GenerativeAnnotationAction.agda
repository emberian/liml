{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeAnnotationAction where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Sigma.Base using (_×_)
import PureLambdaSyntax as L
import PureLambdaStructure as S
open import GenerativeAnnotation
open import GenerativeTelescope
open import GenerativeNormalInversion using (dom; cod; left; right; dom-cong; cod-cong; left-cong; right-cong)
import GenerativeTelescopeActions as E
import GenerativeAnnotationTraversal as Tr

private variable
  Γ Δ : L.Ctx
  a b : L.Ty

module Comparison where
  infixr 18 _∙c_
  _∙c_ = E.eq-trans

  sub-dom : (σ : L.Sub Γ Δ) (A : Ty Γ (a L.⇒ b)) → dom (subTy σ A) ≡ subTy σ (dom A)
  sub-dom σ (pi _ _) = refl

  sub-cod : (σ : L.Sub Γ Δ) (A : Ty Γ (a L.⇒ b)) → cod (subTy σ A) ≡ subTy (L.liftS σ) (cod A)
  sub-cod σ (pi _ _) = refl

  sub-left : (σ : L.Sub Γ Δ) (A : Ty Γ (a L.⊗ b)) → left (subTy σ A) ≡ subTy σ (left A)
  sub-left σ (sigma _ _) = refl

  sub-right : (σ : L.Sub Γ Δ) (A : Ty Γ (a L.⊗ b)) → right (subTy σ A) ≡ subTy (L.liftS σ) (right A)
  sub-right σ (sigma _ _) = refl

  at-result : (σ : L.Sub Γ Δ) {A′ : Ty (Δ L.▻ a) b} (A : Ty (Γ L.▻ a) b)
    {x′ : L.Term Δ a} (x : L.Term Γ a) →
    A′ ≅ subTy (L.liftS σ) A → x′ ≡ L.substT σ x → atTy A′ x′ ≅ subTy σ (atTy A x)
  at-result σ A {x′} x q p = E.sub-eq (L.single x′) q ∙c
    E.eq-path (cong (atTy (subTy (L.liftS σ) A)) p ∙ sym (E.sub-at σ A x))

open Comparison

-- A substitution includes typed code for each referenced slot. The
-- generic induction keeps its exact annotations before and after every
-- binder, including binders introduced by dependent pair annotations.
module Action (M : L.Ctx → L.Ctx → Type)
  (slot : ∀ {Γ Δ a} → M Γ Δ → L.Var Γ a → ExprCode Δ a)
  (under : ∀ {Γ Δ a} → M Γ Δ → M (Γ L.▻ a) (Δ L.▻ a))
  (erase : ∀ {Γ Δ} → M Γ Δ → L.Sub Γ Δ)
  (variable-erases : ∀ {Γ Δ a} (m : M Γ Δ) (v : L.Var Γ a) → term (slot m v) ≡ erase m v)
  (binder-erases : ∀ {Γ Δ a} (m : M Γ Δ) → S.SubEq (erase (under {a = a} m)) (L.liftS (erase m))) where

  module W = Tr.Walk M slot under
  module Q = W.Erasure erase variable-erases binder-erases

  Fit : M Γ Δ → Tel Γ → Tel Δ → Type
  Fit {Γ} m T U = ∀ {c} (v : L.Var Γ c) →
    Okay U (slot m v) × (inferred U (slot m v) ≅ subTy (erase m) (lookup T v))

  module Sound (extend : ∀ {Γ Δ a} (m : M Γ Δ) (T : Tel Γ) (U : Tel Δ)
    {A : Ty Γ a} {B : Ty Δ a} → Fit m T U → B ≅ subTy (erase m) A →
    Fit (under m) (snoc T A) (snoc U B)) where

    -- Synthesis is total on annotated syntax. Even a rejected program has
    -- an inferred family, which can be compared across a paid substitution.
    principal : (m : M Γ Δ) (T : Tel Γ) (U : Tel Δ) → Fit m T U → (t : ExprCode Γ a) →
      inferred U (W.expr m t) ≅ subTy (erase m) (inferred T t)
    principal m T U h (varC v) = snd (h v)
    principal m T U h (lamC A t) = eq-pi d (principal (under m) (snoc T (family A))
      (snoc U (family (W.form m A))) (extend m T U h d) t ∙c
      E.eq-path (E.sub-ext (binder-erases m) (inferred (snoc T (family A)) t)))
      where d = E.eq-path (Q.form-erases m A)
    principal m T U h (appC f x) = at-result (erase m) (cod (inferred T f)) (term x)
      (cod-cong (principal m T U h f) ∙c E.eq-path (sub-cod (erase m) (inferred T f))) (Q.expr-erases m x)
    principal m T U h (pairC B x y) = eq-sigma (principal m T U h x) (E.eq-path (Q.under-form m B))
    principal m T U h (firstC p) = left-cong (principal m T U h p) ∙c E.eq-path (sub-left (erase m) (inferred T p))
    principal m T U h (secondC p) = at-result (erase m) (right (inferred T p)) (L.firstT (term p))
      (right-cong (principal m T U h p) ∙c E.eq-path (sub-right (erase m) (inferred T p)))
      (cong L.firstT (Q.expr-erases m p))
    principal m T U h (asC t F) = E.eq-path (Q.form-erases m F)

    -- The conclusion includes the precise synthesized family of the new
    -- source. In particular the output type may mention its new operands.
    Result : (m : M Γ Δ) (T : Tel Γ) (U : Tel Δ) (t : ExprCode Γ a) → Type
    Result m T U t = Okay U (W.expr m t) × (inferred U (W.expr m t) ≅ subTy (erase m) (inferred T t))

    mutual
      form : (m : M Γ Δ) (T : Tel Γ) (U : Tel Δ) (h : Fit m T U)
        (F : FormCode Γ a) → OkayF T F → OkayF U (W.form m F)
      form m T U h nameC ok = ok
      form m T U h (replyC k) ok = fst (expr m T U h k ok)
      form m T U h (piC A B) (p , q) = form m T U h A p ,
        form (under m) (snoc T (family A)) (snoc U (family (W.form m A)))
          (extend m T U h (E.eq-path (Q.form-erases m A))) B q
      form m T U h (sigmaC A B) (p , q) = form m T U h A p ,
        form (under m) (snoc T (family A)) (snoc U (family (W.form m A)))
          (extend m T U h (E.eq-path (Q.form-erases m A))) B q

      expr : (m : M Γ Δ) (T : Tel Γ) (U : Tel Δ) (h : Fit m T U)
        (t : ExprCode Γ a) → Okay T t → Result m T U t
      expr m T U h (varC v) ok = h v
      expr m T U h (lamC A t) (p , q) = (form m T U h A p , fst body) ,
        eq-pi domain (snd body ∙c E.eq-path (E.sub-ext (binder-erases m) (inferred (snoc T (family A)) t)))
        where
        domain = E.eq-path (Q.form-erases m A)
        body = expr (under m) (snoc T (family A)) (snoc U (family (W.form m A))) (extend m T U h domain) t q
      expr m T U h (appC f x) (p , q , k) =
        (fst fn , fst arg , snd arg ∙c E.sub-eq (erase m) k ∙c E.eq-sym new-dom) ,
        at-result (erase m) (cod (inferred T f)) (term x) new-cod (Q.expr-erases m x)
        where
        fn = expr m T U h f p
        arg = expr m T U h x q
        new-dom = dom-cong (snd fn) ∙c E.eq-path (sub-dom (erase m) (inferred T f))
        new-cod = cod-cong (snd fn) ∙c E.eq-path (sub-cod (erase m) (inferred T f))
      expr m T U h (pairC B x y) (p , q , r , k) =
        (fst l , f , fst o , snd o ∙c E.sub-eq (erase m) k ∙c E.eq-sym expected) , eq-sigma (snd l) nB
        where
        l = expr m T U h x p
        f = form (under m) (snoc T (inferred T x)) (snoc U (inferred U (W.expr m x)))
          (extend m T U h (snd l)) B q
        o = expr m T U h y r
        nB = E.eq-path (Q.under-form m B)
        expected = at-result (erase m) (family B) (term x) nB (Q.expr-erases m x)
      expr m T U h (firstC t) p = fst z , left-cong (snd z) ∙c E.eq-path (sub-left (erase m) (inferred T t))
        where z = expr m T U h t p
      expr m T U h (secondC t) p = fst z ,
        at-result (erase m) (right (inferred T t)) (L.firstT (term t)) codomain (cong L.firstT (Q.expr-erases m t))
        where
        z = expr m T U h t p
        codomain = right-cong (snd z) ∙c E.eq-path (sub-right (erase m) (inferred T t))
      expr m T U h (asC t F) (p , q , k) =
        (fst z , form m T U h F q , snd z ∙c E.sub-eq (erase m) k ∙c E.eq-sym nF) , nF
        where
        z = expr m T U h t p
        nF = E.eq-path (Q.form-erases m F)
