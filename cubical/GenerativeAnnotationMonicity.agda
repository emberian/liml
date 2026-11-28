{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeAnnotationMonicity where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (tt)
open import Cubical.Data.List.Base using (List; []; _∷_)
import PureLambdaSyntax as L
import PureLambdaStructure as S
open import GenerativeAnnotation
open import GenerativeTelescope
import GenerativeTelescopeActions as E
open import GenerativeNormalInversion using (dom; dom-cong)
import GenerativeAnnotationAction as Action
import GenerativeAnnotatedRequest as Raw
import GenerativeRequestSource as Source
import GenerativeGateReflection as Trace
open Action.Comparison using (_∙c_; sub-dom; at-result)

private variable
  Γ Δ : L.Ctx
  a : L.Ty

append : L.Ctx → List L.Ty → L.Ctx
append Γ [] = Γ
append Γ (a ∷ bs) = append (Γ L.▻ a) bs

module For (M : L.Ctx → L.Ctx → Type)
  (slot : ∀ {Γ Δ a} → M Γ Δ → L.Var Γ a → ExprCode Δ a)
  (under : ∀ {Γ Δ a} → M Γ Δ → M (Γ L.▻ a) (Δ L.▻ a))
  (erase : ∀ {Γ Δ} → M Γ Δ → L.Sub Γ Δ)
  (variable-erases : ∀ {Γ Δ a} (m : M Γ Δ) (v : L.Var Γ a) → term (slot m v) ≡ erase m v)
  (binder-erases : ∀ {Γ Δ a} (m : M Γ Δ) → S.SubEq (erase (under {a = a} m)) (L.liftS (erase m))) where
  module A = Action.Action M slot under erase variable-erases binder-erases
  module W = A.W
  module Q = A.Q

  lifts : (as : List L.Ty) → M Γ Δ → M (append Γ as) (append Δ as)
  lifts [] m = m
  lifts (a ∷ as) m = lifts as (under {a = a} m)

  -- The same finite list of fresh binders is opened in both scopes.
  -- A source can choose the arities it needs, including higher-order ones.
  Monic : M Γ Δ → Type
  Monic {Γ} m = (as : List L.Ty) → ∀ {a} (s t : L.Term (append Γ as) a) →
    L.substT (erase (lifts as m)) s L.≈ L.substT (erase (lifts as m)) t → s L.≈ t

  private
    hereunder : (m : M Γ Δ) → Monic m → Monic (under {a = a} m)
    hereunder {a = a} m mon as = mon (a ∷ as)

  reflect-family : (m : M Γ Δ) → Monic m → (A B : Ty Γ a) →
    subTy (erase m) A ≅ subTy (erase m) B → A ≅ B
  reflect-family m mon name name _ = eq-name
  reflect-family m mon (reply s) (reply t) (eq-reply e) = eq-reply (mon [] s t e)
  reflect-family m mon (pi A B) (pi C D) (eq-pi e f) = eq-pi (reflect-family m mon A C e)
    (reflect-family (under m) (hereunder m mon) B D
      (E.eq-path (E.sub-ext (binder-erases m) B) ∙c f ∙c E.eq-path (sym (E.sub-ext (binder-erases m) D))))
  reflect-family m mon (sigma A B) (sigma C D) (eq-sigma e f) = eq-sigma (reflect-family m mon A C e)
    (reflect-family (under m) (hereunder m mon) B D
      (E.eq-path (E.sub-ext (binder-erases m) B) ∙c f ∙c E.eq-path (sym (E.sub-ext (binder-erases m) D))))

  module Paid (extend : ∀ {Γ Δ a} (m : M Γ Δ) (T : Tel Γ) (U : Tel Δ)
    {A : Ty Γ a} {B : Ty Δ a} → A.Fit m T U → B ≅ subTy (erase m) A →
    A.Fit (under m) (snoc T A) (snoc U B)) where
    module Ahead = A.Sound extend

    -- A reflected comparison may have different inferred endpoints on
    -- the target. Both are brought back to the images of the old types.
    pull : (m : M Γ Δ) → Monic m → (A B : Ty Γ a) → {U V : Ty Δ a} →
      U ≅ subTy (erase m) A → V ≅ subTy (erase m) B → U ≅ V → A ≅ B
    pull m mon A B u v e = reflect-family m mon A B (E.eq-sym u ∙c e ∙c v)

    mutual
      form : (m : M Γ Δ) → Monic m → (T : Tel Γ) (U : Tel Δ) → A.Fit m T U →
        (C : FormCode Γ a) → OkayF U (W.form m C) → OkayF T C
      form m mon T U h nameC _ = tt
      form m mon T U h (replyC e) q = expr m mon T U h e q
      form m mon T U h (piC A B) (p , q) = form m mon T U h A p , form (under m) (hereunder m mon)
        (snoc T (family A)) (snoc U (family (W.form m A))) (extend m T U h (E.eq-path (Q.form-erases m A))) B q
      form m mon T U h (sigmaC A B) (p , q) = form m mon T U h A p , form (under m) (hereunder m mon)
        (snoc T (family A)) (snoc U (family (W.form m A))) (extend m T U h (E.eq-path (Q.form-erases m A))) B q

      expr : (m : M Γ Δ) → Monic m → (T : Tel Γ) (U : Tel Δ) → A.Fit m T U →
        (e : ExprCode Γ a) → Okay U (W.expr m e) → Okay T e
      expr m mon T U h (varC v) _ = tt
      expr m mon T U h (lamC A b) (p , q) = form m mon T U h A p , expr (under m) (hereunder m mon)
        (snoc T (family A)) (snoc U (family (W.form m A))) (extend m T U h (E.eq-path (Q.form-erases m A))) b q
      expr m mon T U h (appC f x) (p , q , k) = expr m mon T U h f p , expr m mon T U h x q ,
        pull m mon (inferred T x) (dom (inferred T f)) (Ahead.principal m T U h x)
          (dom-cong (Ahead.principal m T U h f) ∙c E.eq-path (sub-dom (erase m) (inferred T f))) k
      expr m mon T U h (pairC B x y) (p , q , r , k) = expr m mon T U h x p ,
        form (under m) (hereunder m mon) (snoc T (inferred T x)) (snoc U (inferred U (W.expr m x)))
          (extend m T U h (Ahead.principal m T U h x)) B q ,
        expr m mon T U h y r , pull m mon (inferred T y) (atTy (family B) (term x))
          (Ahead.principal m T U h y) (at-result (erase m) (family B) (term x)
            (E.eq-path (Q.under-form m B)) (Q.expr-erases m x)) k
      expr m mon T U h (firstC t) p = expr m mon T U h t p
      expr m mon T U h (secondC t) p = expr m mon T U h t p
      expr m mon T U h (asC t F) (p , q , k) = expr m mon T U h t p , form m mon T U h F q ,
        pull m mon (inferred T t) (family F) (Ahead.principal m T U h t) (E.eq-path (Q.form-erases m F)) k

    module Check (m : M Γ Δ) (mon : Monic m) (T : Tel Γ) (U : Tel Δ) (fit : A.Fit m T U) where
      ahead : (e : ExprCode Γ a) (C : Ty Γ a) {B : Ty Δ a} → B ≅ subTy (erase m) C →
        Raw.Fits T C e → Raw.Fits U B (W.expr m e)
      ahead e C target (ok , eq) = fst (Ahead.expr m T U fit e ok) ,
        Ahead.principal m T U fit e ∙c E.sub-eq (erase m) eq ∙c E.eq-sym target

      behind : (e : ExprCode Γ a) (C : Ty Γ a) {B : Ty Δ a} → B ≅ subTy (erase m) C →
        Raw.Fits U B (W.expr m e) → Raw.Fits T C e
      behind e C target (ok , eq) = expr m mon T U fit e ok ,
        pull m mon (inferred T e) C (Ahead.principal m T U fit e) target eq

    frame : M Γ Δ → Raw.Operands Γ → Raw.Operands Δ
    frame m (Raw.frame k w d c) = Raw.frame (W.expr m k) (W.expr m w)
      (W.expr (under m) d) (W.expr (under m) c)

    module Frame (m : M Γ Δ) (mon : Monic m) (T : Tel Γ) (U : Tel Δ) (V : Valid T) (W′ : Valid U)
      (fit : A.Fit m T U) (d : Raw.Operands Γ) where
      module Old = Raw.At T V d
      module New = Raw.At U W′ (frame m d)
      private
        open Raw.Operands d
        k-family = E.eq-path (cong reply (Q.expr-erases m key))
        d-family = E.eq-path (cong reply (Q.expr-erases (under m) destination))
        module Before = Check m mon T U fit
        module After = Check (under m) (hereunder m mon) Old.Next New.Next (extend m T U fit k-family)

      ahead : Old.Receipt → New.Receipt
      ahead r = New.checked (Before.ahead key name eq-name checked-key)
        (Before.ahead permit (reply (term key)) k-family checked-permit)
        (After.ahead destination name eq-name checked-destination)
        (After.ahead callback (reply (term destination)) d-family checked-callback)
        where open Old.Receipt r

      behind : New.Receipt → Old.Receipt
      behind r = Old.checked (Before.behind key name eq-name checked-key)
        (Before.behind permit (reply (term key)) k-family checked-permit)
        (After.behind destination name eq-name checked-destination)
        (After.behind callback (reply (term destination)) d-family checked-callback)
        where open New.Receipt r

      private
        module RD = Trace.For Old.KeyOK Old.WarrantOK Old.DestinationOK Old.CallbackOK (Source.Request T) Old.request-at
        module RU = Trace.For New.KeyOK New.WarrantOK New.DestinationOK New.CallbackOK (Source.Request U) New.request-at
        agreement : Trace.Backs RD.Conditions RU.Conditions
        agreement =
          Trace.both (Before.ahead key name eq-name) (Before.behind key name eq-name) (
          Trace.both (Before.ahead permit (reply (term key)) k-family) (Before.behind permit (reply (term key)) k-family) (
          Trace.both (After.ahead destination name eq-name) (After.behind destination name eq-name) (
          Trace.both (After.ahead callback (reply (term destination)) d-family)
            (After.behind callback (reply (term destination)) d-family) Trace.nil)))

      same-obligation : Old.grade Old.receive ≡ New.grade New.receive
      same-obligation = Trace.same {s = Old.grade Old.receive} {t = New.grade New.receive}
        agreement (RD.read Old.receive) (RU.read New.receive)
