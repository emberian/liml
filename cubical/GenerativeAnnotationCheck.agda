{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeAnnotationCheck where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Unit.Base using (tt)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import PureLambdaSyntax as L
open import GenerativeTelescope
import GenerativeTelescopeSubstitution as S
open import GenerativeTelescopeConversion using (conversion)
open import GenerativeNormalInversion using (dom; function-form; eliminate; project-left; project-right)
open import GenerativeAnnotation

private variable
  Γ : L.Ctx
  a : L.Ty
  T : Tel Γ

private
  key-name : (A : Ty Γ L.key) → A ≡ name
  key-name name = refl

mutual
  formation : Valid T → (C : FormCode Γ a) → OkayF T C → Form T (family C)
  formation V nameC h = nameF
  formation {T = T} V (replyC e) h = replyF (S.retag (key-name (inferred T e)) (typing V e h))
  formation V (piC A B) (l , r) = piF F (formation (snocV V F) B r)
    where F = formation V A l
  formation V (sigmaC A B) (l , r) = sigmaF F (formation (snocV V F) B r)
    where F = formation V A l

  typing : Valid T → (e : ExprCode Γ a) → Okay T e → Has T (inferred T e) (term e)
  typing V (varC v) _ = var v
  typing V (lamC A b) (l , r) = lam F (typing (snocV V F) b r)
    where F = formation V A l
  typing {T = T} V (appC f x) (l , r , accept) =
    eliminate (inferred T f) V h (conv accept (function-form (S.formation V h)) (typing V x r))
    where h = typing V f l
  typing V (pairC B x y) (l , b , r , accept) =
    pair G h (conv accept (S.singleForm h G) (typing V y r))
    where
    h = typing V x l
    G = formation (snocV V (S.formation V h)) B b
  typing {T = T} V (firstC p) h = project-left (inferred T p) V (typing V p h)
  typing {T = T} V (secondC p) h = project-right (inferred T p) V (typing V p h)
  typing V (asC e A) (h , F , accept) = conv accept (formation V A F) (typing V e h)

private
  infixr 2 _and_
  _and_ : ∀ {P Q : Type} → Dec P → Dec Q → Dec (P × Q)
  no bad and _ = no (λ p → bad (fst p))
  yes p and no bad = no (λ q → bad (snd q))
  yes p and yes q = yes (p , q)

  -- Checking the code is structural. Soundness above requires the
  -- receiver to establish the validity of its own initial telescope.
  mutual
    verifyF : (T : Tel Γ) (C : FormCode Γ a) → Dec (OkayF T C)
    verifyF T nameC = yes tt
    verifyF T (replyC e) = verify T e
    verifyF T (piC A B) = verifyF T A and verifyF (snoc T (family A)) B
    verifyF T (sigmaC A B) = verifyF T A and verifyF (snoc T (family A)) B

    verify : (T : Tel Γ) (e : ExprCode Γ a) → Dec (Okay T e)
    verify T (varC x) = yes tt
    verify T (lamC A b) = verifyF T A and verify (snoc T (family A)) b
    verify T (appC f x) = verify T f and verify T x and conversion (inferred T x) (dom (inferred T f))
    verify T (pairC B x y) = verify T x and verifyF (snoc T (inferred T x)) B and verify T y
      and conversion (inferred T y) (atTy (family B) (term x))
    verify T (firstC p) = verify T p
    verify T (secondC p) = verify T p
    verify T (asC e A) = verify T e and verifyF T A and conversion (inferred T e) (family A)

checkForm : Valid T → (C : FormCode Γ a) → Dec (OkayF T C)
checkForm {T = T} _ = verifyF T

check : Valid T → (e : ExprCode Γ a) → Dec (Okay T e)
check {T = T} _ = verify T

expect : ∀ {A : Ty Γ a} → Valid T → Form T A → (e : ExprCode Γ a) → Dec (Okay T e × (inferred T e ≅ A))
expect {T = T} {A = A} V _ e = check V e and conversion (inferred T e) A

expected : ∀ {A : Ty Γ a} → Valid T → Form T A → (e : ExprCode Γ a) →
  Okay T e × (inferred T e ≅ A) → Has T A (term e)
expected V F e (h , accept) = conv accept F (typing V e h)
