{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeKeyContraction where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just; map-Maybe)
open import Cubical.Data.Nat.Base using (ℕ)
import PureLambdaSyntax as L
import PureLambdaDirected as P
import PureLambdaStructure as Structure
import GenerativeAnnotation as A
import GenerativeAnnotationTraversal as Tr
import GenerativeGroundSelectors as Q

private variable
  Γ : L.Ctx
  a b : L.Ty
  p : List ℕ

replace : A.ExprCode Γ a → Tr.Sub (Γ L.▻ a) Γ
replace arg L.vz = arg
replace arg (L.vs v) = A.varC v

private
  single : ∀ (arg : A.ExprCode Γ a) → Structure.SubEq (Tr.erase (replace arg)) (L.single (A.term arg))
  single arg L.vz = refl
  single arg (L.vs v) = refl

-- The address selects one redex in the annotated term tree. Branch 0
-- enters a unary operand or a left operand; branch 1 enters a right
-- operand. Binder descriptions and type ascriptions survive the walk.
data Step : ∀ {Γ a} → List ℕ → A.ExprCode Γ a → A.ExprCode Γ a → Type where
  βfun : ∀ {A : A.FormCode Γ a} {x : A.ExprCode Γ a} {body : A.ExprCode (Γ L.▻ a) b} →
    Step [] (A.appC (A.lamC A body) x) (Tr.Move.expr (replace x) body)
  βfst : ∀ {B : A.FormCode (Γ L.▻ a) b} {x y} → Step [] (A.firstC (A.pairC B x y)) x
  βsnd : ∀ {B : A.FormCode (Γ L.▻ a) b} {x y} → Step [] (A.secondC (A.pairC B x y)) y
  lambda : ∀ {A : A.FormCode Γ a} {x y : A.ExprCode (Γ L.▻ a) b} → Step p x y →
    Step (0 ∷ p) (A.lamC A x) (A.lamC A y)
  function : ∀ {f h : A.ExprCode Γ (a L.⇒ b)} {z} → Step p f h → Step (0 ∷ p) (A.appC f z) (A.appC h z)
  argument : ∀ {f : A.ExprCode Γ (a L.⇒ b)} {x y} → Step p x y → Step (1 ∷ p) (A.appC f x) (A.appC f y)
  left : ∀ {B : A.FormCode (Γ L.▻ a) b} {x y z} → Step p x y → Step (0 ∷ p) (A.pairC B x z) (A.pairC B y z)
  right : ∀ {B : A.FormCode (Γ L.▻ a) b} {x y z} → Step p x y → Step (1 ∷ p) (A.pairC B z x) (A.pairC B z y)
  first : ∀ {x y : A.ExprCode Γ (a L.⊗ b)} → Step p x y → Step (0 ∷ p) (A.firstC x) (A.firstC y)
  second : ∀ {x y : A.ExprCode Γ (a L.⊗ b)} → Step p x y → Step (0 ∷ p) (A.secondC x) (A.secondC y)
  ascribe : ∀ {x y : A.ExprCode Γ a} {F} → Step p x y → Step (0 ∷ p) (A.asC x F) (A.asC y F)

Result : (p : List ℕ) → A.ExprCode Γ a → Type
Result {Γ} {a} p t = Σ[ u ∈ A.ExprCode Γ a ] Step p t u

step : (p : List ℕ) (t : A.ExprCode Γ a) → Maybe (Result p t)
step [] (A.appC (A.lamC F body) arg) = just (_ , βfun)
step [] (A.firstC (A.pairC F x y)) = just (x , βfst)
step [] (A.secondC (A.pairC F x y)) = just (y , βsnd)
step (0 ∷ p) (A.lamC F x) = map-Maybe (λ { (v , e) → _ , lambda e }) (step p x)
step (0 ∷ p) (A.appC f x) = map-Maybe (λ { (v , e) → _ , function e }) (step p f)
step (1 ∷ p) (A.appC f x) = map-Maybe (λ { (v , e) → _ , argument e }) (step p x)
step (0 ∷ p) (A.pairC B x y) = map-Maybe (λ { (v , e) → _ , left e }) (step p x)
step (1 ∷ p) (A.pairC B x y) = map-Maybe (λ { (v , e) → _ , right e }) (step p y)
step (0 ∷ p) (A.firstC x) = map-Maybe (λ { (v , e) → _ , first e }) (step p x)
step (0 ∷ p) (A.secondC x) = map-Maybe (λ { (v , e) → _ , second e }) (step p x)
step (0 ∷ p) (A.asC x F) = map-Maybe (λ { (v , e) → _ , ascribe e }) (step p x)
step _ _ = nothing

directed : ∀ {x y : A.ExprCode Γ a} → Step p x y → P.Step (A.term x) (A.term y)
directed (βfun {x = x} {body}) = P.chain (P.betaS (A.term body) (A.term x))
  (P.path (sym (Tr.Erases.expr-erases (replace x) body ∙ Structure.subst-cong (single x) (A.term body))))
directed βfst = P.fstBetaS _ _
directed βsnd = P.sndBetaS _ _
directed (lambda e) = P.lamS (directed e)
directed (function e) = P.appS (directed e) P.stay
directed (argument e) = P.appS P.stay (directed e)
directed (left e) = P.pairS (directed e) P.stay
directed (right e) = P.pairS P.stay (directed e)
directed (first e) = P.firstS (directed e)
directed (second e) = P.secondS (directed e)
directed (ascribe e) = directed e

equation : ∀ {x y : A.ExprCode Γ a} → Step p x y → A.term x L.≈ A.term y
equation e = P.equation (directed e)

-- The owner identified at the checkpoint is the very same binder, even
-- when another name at the cut denotes the same external address.
owner-stable : (g : Q.Ground Γ) {x y : A.ExprCode Γ L.key} →
  Step p x y → Q.key-slot g (A.term x) ≡ Q.key-slot g (A.term y)
owner-stable g {x} {y} e = Q.key-unique _ _ (L.eq-trans (L.eq-sym (Q.key-eq g (A.term x)))
  (L.eq-trans (equation e) (Q.key-eq g (A.term y))))

-- Every inhabitant of the addressed relation is recovered by the evaluator.
-- This includes the typed edge itself, rather than just the unannotated key.
computes : ∀ {x y : A.ExprCode Γ a} → (e : Step p x y) → step p x ≡ just (y , e)
computes βfun = refl
computes βfst = refl
computes βsnd = refl
computes (lambda e) i = map-Maybe (λ { (v , h) → _ , lambda h }) (computes e i)
computes (function e) i = map-Maybe (λ { (v , h) → _ , function h }) (computes e i)
computes (argument e) i = map-Maybe (λ { (v , h) → _ , argument h }) (computes e i)
computes (left e) i = map-Maybe (λ { (v , h) → _ , left h }) (computes e i)
computes (right e) i = map-Maybe (λ { (v , h) → _ , right h }) (computes e i)
computes (first e) i = map-Maybe (λ { (v , h) → _ , first h }) (computes e i)
computes (second e) i = map-Maybe (λ { (v , h) → _ , second h }) (computes e i)
computes (ascribe e) i = map-Maybe (λ { (v , h) → _ , ascribe h }) (computes e i)
