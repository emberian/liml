{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeAnnotation where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Unit.Base using (Unit)
open import Cubical.Data.Sigma.Base using (_×_)
import PureLambdaSyntax as L
open import GenerativeTelescope
open import GenerativeNormalInversion using (dom; cod; left; right)

-- A parked computation may contain redexes. A lambda records its input
-- family; a pair records how the second field depends on the first.
-- An explicit ascription can change a synthesized family at a conversion.
-- Even the keys inside the annotations are written, scoped expressions.
mutual
  data FormCode (Γ : L.Ctx) : L.Ty → Type where
    nameC : FormCode Γ L.key
    replyC : ExprCode Γ L.key → FormCode Γ L.ticket
    piC : ∀ {a b} → FormCode Γ a → FormCode (Γ L.▻ a) b → FormCode Γ (a L.⇒ b)
    sigmaC : ∀ {a b} → FormCode Γ a → FormCode (Γ L.▻ a) b → FormCode Γ (a L.⊗ b)

  data ExprCode (Γ : L.Ctx) : L.Ty → Type where
    varC : ∀ {a} → L.Var Γ a → ExprCode Γ a
    lamC : ∀ {a b} → FormCode Γ a → ExprCode (Γ L.▻ a) b → ExprCode Γ (a L.⇒ b)
    appC : ∀ {a b} → ExprCode Γ (a L.⇒ b) → ExprCode Γ a → ExprCode Γ b
    pairC : ∀ {a b} → FormCode (Γ L.▻ a) b → ExprCode Γ a → ExprCode Γ b → ExprCode Γ (a L.⊗ b)
    firstC : ∀ {a b} → ExprCode Γ (a L.⊗ b) → ExprCode Γ a
    secondC : ∀ {a b} → ExprCode Γ (a L.⊗ b) → ExprCode Γ b
    asC : ∀ {a} → ExprCode Γ a → FormCode Γ a → ExprCode Γ a

private variable
  Γ : L.Ctx
  a : L.Ty

term : ExprCode Γ a → L.Term Γ a
term (varC v) = L.var v
term (lamC A b) = L.lam (term b)
term (appC f x) = L.app (term f) (term x)
term (pairC B x y) = L.pairT (term x) (term y)
term (firstC e) = L.firstT (term e)
term (secondC e) = L.secondT (term e)
term (asC e F) = term e

family : FormCode Γ a → Ty Γ a
family nameC = name
family (replyC e) = reply (term e)
family (piC A B) = pi (family A) (family B)
family (sigmaC A B) = sigma (family A) (family B)

inferred : (T : Tel Γ) → ExprCode Γ a → Ty Γ a
inferred T (varC v) = lookup T v
inferred T (lamC A b) = pi (family A) (inferred (snoc T (family A)) b)
inferred T (appC f x) = atTy (cod (inferred T f)) (term x)
inferred T (pairC B x y) = sigma (inferred T x) (family B)
inferred T (firstC e) = left (inferred T e)
inferred T (secondC e) = atTy (right (inferred T e)) (L.firstT (term e))
inferred T (asC e F) = family F

-- Verification checks annotations all the way under binders. Erasure
-- alone could discard an ill-typed argument to a constant function.
mutual
  OkayF : (T : Tel Γ) → FormCode Γ a → Type
  OkayF T nameC = Unit
  OkayF T (replyC e) = Okay T e
  OkayF T (piC A B) = OkayF T A × OkayF (snoc T (family A)) B
  OkayF T (sigmaC A B) = OkayF T A × OkayF (snoc T (family A)) B

  Okay : (T : Tel Γ) → ExprCode Γ a → Type
  Okay T (varC v) = Unit
  Okay T (lamC A b) = OkayF T A × Okay (snoc T (family A)) b
  Okay T (appC f x) = Okay T f × Okay T x × (inferred T x ≅ dom (inferred T f))
  Okay T (pairC B x y) = Okay T x × OkayF (snoc T (inferred T x)) B ×
    Okay T y × (inferred T y ≅ atTy (family B) (term x))
  Okay T (firstC e) = Okay T e
  Okay T (secondC e) = Okay T e
  Okay T (asC e F) = Okay T e × OkayF T F × (inferred T e ≅ family F)
