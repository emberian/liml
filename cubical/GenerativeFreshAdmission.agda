{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeFreshAdmission where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit.Base using (tt)
import PureLambdaSyntax as L
open import GenerativeTelescope
open import GenerativeAnnotation
open import GenerativeNormalInversion using (dom)
import GenerativeTelescopeActions as E
import GenerativeTelescopeSubstitution as S
import GenerativeAnnotationTraversal as Tr
import GenerativeAnnotationMovement as M
import GenerativeAnnotationRenaming as R
import GenerativeRenamingReflection as Inj
import GenerativeAnnotatedRequest as A
import GenerativeRequestSource as Source
import GenerativeGateReflection as Trace

private variable
  Γ Δ : L.Ctx
  a b : L.Ty

private
  -- The compared families can contain different original expressions.
  -- Injectivity reflects their judgmental conversion through renaming.
  pull : (r : L.Ren Γ Δ) (inj : Inj.Injective r) {A B : Ty Γ a} {A′ B′ : Ty Δ a} →
    A′ ≡ renTy r A → B′ ≡ renTy r B → A′ ≅ B′ → A ≅ B
  pull r h p q eq = Inj.reflect-family r h
    (E.eq-trans (E.eq-path (sym p)) (E.eq-trans eq (E.eq-path q)))

mutual
  reflectF : (r : L.Ren Γ Δ) (T : Tel Γ) (U : Tel Δ) → Inj.Injective r →
    S.RenFit T U r → (A : FormCode Γ a) → OkayF U (Tr.Ren.form r A) → OkayF T A
  reflectF r T U i h nameC ok = tt
  reflectF r T U i h (replyC k) ok = reflectE r T U i h k ok
  reflectF r T U i h (piC A B) (p , q) = reflectF r T U i h A p ,
    reflectF (L.liftR r) (snoc T (family A)) (snoc U (family (Tr.Ren.form r A)))
      (Inj.lift-injective r i) (R.extend r T U h (R.form r A)) B q
  reflectF r T U i h (sigmaC A B) (p , q) = reflectF r T U i h A p ,
    reflectF (L.liftR r) (snoc T (family A)) (snoc U (family (Tr.Ren.form r A)))
      (Inj.lift-injective r i) (R.extend r T U h (R.form r A)) B q

  reflectE : (r : L.Ren Γ Δ) (T : Tel Γ) (U : Tel Δ) → Inj.Injective r →
    S.RenFit T U r → (e : ExprCode Γ a) → Okay U (Tr.Ren.expr r e) → Okay T e
  reflectE r T U i h (varC v) _ = tt
  reflectE r T U i h (lamC A t) (p , q) = reflectF r T U i h A p ,
    reflectE (L.liftR r) (snoc T (family A)) (snoc U (family (Tr.Ren.form r A)))
      (Inj.lift-injective r i) (R.extend r T U h (R.form r A)) t q
  reflectE r T U i h (appC f x) (p , q , eq) =
    reflectE r T U i h f p , reflectE r T U i h x q ,
      pull r i (R.principal r T U h x) (cong dom (R.principal r T U h f) ∙ R.ren-dom r (inferred T f)) eq
  reflectE r T U i h (pairC B x y) (p , q , s , eq) =
    reflectE r T U i h x p ,
    reflectF (L.liftR r) (snoc T (inferred T x)) (snoc U (inferred U (Tr.Ren.expr r x)))
      (Inj.lift-injective r i) (R.extend r T U h (R.principal r T U h x)) B q ,
    reflectE r T U i h y s , pull r i (R.principal r T U h y)
      (R.at r (R.form (L.liftR r) B) (R.expr r x)) eq
  reflectE r T U i h (firstC p) ok = reflectE r T U i h p ok
  reflectE r T U i h (secondC p) ok = reflectE r T U i h p ok
  reflectE r T U i h (asC e F) (p , q , eq) = reflectE r T U i h e p , reflectF r T U i h F q ,
    pull r i (R.principal r T U h e) (R.form r F) eq

-- Old operands are marked by renaming their slots. Any operations
-- written after the extension may use fresh slots and have their own obligations.
frame : L.Ren Γ Δ → A.Operands Γ → A.Operands Δ
frame r (A.frame k w d c) = A.frame (Tr.Ren.expr r k) (Tr.Ren.expr r w)
  (Tr.Ren.expr (L.liftR r) d) (Tr.Ren.expr (L.liftR r) c)

module At {Γ Δ} (r : L.Ren Γ Δ) (T : Tel Γ) (U : Tel Δ) (i : Inj.Injective r) (h : S.RenFit T U r) where
  private
    paid : M.Rename.Fit r T U
    paid v = tt , E.eq-path (h v ∙ sym (Tr.as-renaming r (lookup T v)))

  ahead : (e : ExprCode Γ a) (F : Ty Γ a) {B : Ty Δ a} → B ≡ renTy r F →
    A.Fits T F e → A.Fits U B (Tr.Ren.expr r e)
  ahead e F p (ok , eq) = fst (M.Renaming.expr r T U paid e ok) ,
    E.eq-trans (E.eq-path (R.principal r T U h e)) (E.eq-trans (E.ren-eq r eq) (E.eq-path (sym p)))

  behind : (e : ExprCode Γ a) (F : Ty Γ a) {B : Ty Δ a} → B ≡ renTy r F →
    A.Fits U B (Tr.Ren.expr r e) → A.Fits T F e
  behind e F p (ok , eq) = reflectE r T U i h e ok , pull r i (R.principal r T U h e) p eq

module Frame {Γ Δ} (T : Tel Γ) (U : Tel Δ) (v : Valid T) (w : Valid U)
  (r : L.Ren Γ Δ) (i : Inj.Injective r) (h : S.RenFit T U r) (d : A.Operands Γ) where
  module Old = A.At T v d
  module New = A.At U w (frame r d)
  open A.Operands d
  module Base = At r T U i h

  key-ancestry : reply (term (Tr.Ren.expr r key)) ≡ renTy r (reply (term key))
  key-ancestry = cong reply (R.expr r key)

  module Next = At (L.liftR r) Old.Next New.Next (Inj.lift-injective r i) (R.extend r T U h key-ancestry)

  callback-ancestry : reply (term (Tr.Ren.expr (L.liftR r) destination)) ≡ renTy (L.liftR r) (reply (term destination))
  callback-ancestry = cong reply (R.expr (L.liftR r) destination)

  ahead : Old.Receipt → New.Receipt
  ahead q = New.checked (Base.ahead key name refl checked-key)
    (Base.ahead permit (reply (term key)) key-ancestry checked-permit)
    (Next.ahead destination name refl checked-destination)
    (Next.ahead callback (reply (term destination)) callback-ancestry checked-callback)
    where open Old.Receipt q

  behind : New.Receipt → Old.Receipt
  behind q = Old.checked (Base.behind key name refl checked-key)
    (Base.behind permit (reply (term key)) key-ancestry checked-permit)
    (Next.behind destination name refl checked-destination)
    (Next.behind callback (reply (term destination)) callback-ancestry checked-callback)
    where open New.Receipt q

  private
    module RD = Trace.For Old.KeyOK Old.WarrantOK Old.DestinationOK Old.CallbackOK (Source.Request T) Old.request-at
    module RU = Trace.For New.KeyOK New.WarrantOK New.DestinationOK New.CallbackOK (Source.Request U) New.request-at

    agreement : Trace.Backs RD.Conditions RU.Conditions
    agreement =
      Trace.both (Base.ahead key name refl) (Base.behind key name refl) (
      Trace.both (Base.ahead permit (reply (term key)) key-ancestry) (Base.behind permit (reply (term key)) key-ancestry) (
      Trace.both (Next.ahead destination name refl) (Next.behind destination name refl) (
      Trace.both (Next.ahead callback (reply (term destination)) callback-ancestry)
        (Next.behind callback (reply (term destination)) callback-ancestry) Trace.nil)))

  same-obligation : Old.grade Old.receive ≡ New.grade New.receive
  same-obligation = Trace.same {s = Old.grade Old.receive} {t = New.grade New.receive}
    agreement (RD.read Old.receive) (RU.read New.receive)

-- F may be a fresh reply license for which no witness has been issued.
-- Its formation is enough to compare decisions on all previously written code.
fresh : (T : Tel Γ) (v : Valid T) (F : Ty Γ a) (formation : Form T F) (d : A.Operands Γ) →
  A.At.grade T v d (A.At.receive T v d) ≡
  A.At.grade (snoc T F) (snocV v formation) (frame L.wk d) (A.At.receive (snoc T F) (snocV v formation) (frame L.wk d))
fresh T v F formation d = Frame.same-obligation T (snoc T F) v (snocV v formation)
  L.wk Inj.wk-injective (S.weakening {T = T} {A = F}) d
