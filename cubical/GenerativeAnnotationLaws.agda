{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeAnnotationLaws where

open import Cubical.Foundations.Prelude hiding (Sub; lift)
import PureLambdaSyntax as L
open import GenerativeAnnotation
import GenerativeAnnotationTraversal as Tr

private variable
  Γ Δ Θ Ξ : L.Ctx
  a b : L.Ty

record Action : Type₁ where
  constructor action
  field
    Map : L.Ctx → L.Ctx → Type
    slot : ∀ {Γ Δ a} → Map Γ Δ → L.Var Γ a → ExprCode Δ a
    under : ∀ {Γ Δ a} → Map Γ Δ → Map (Γ L.▻ a) (Δ L.▻ a)
  module Apply = Tr.Walk Map slot under

ren sub : Action
ren = action (λ Γ Δ → L.Ren Γ Δ) (λ r v → varC (r v)) L.liftR
sub = action Tr.Sub (λ σ v → σ v) Tr.lift

-- A slot equation is sufficient to fuse traversals if it is stable
-- at each newly bound variable. This single induction covers renaming,
-- substitution, and both mixed compositions, even inside annotations.
module Fusion (α β γ : Action) where
  private
    module A = Action α
    module B = Action β
    module C = Action γ
  module By
    (Rel : ∀ {Γ Δ Θ} → A.Map Γ Δ → B.Map Δ Θ → C.Map Γ Θ → Type)
    (step : ∀ {Γ Δ Θ a} {m : A.Map Γ Δ} {n : B.Map Δ Θ} {o : C.Map Γ Θ} →
      Rel m n o → Rel (A.under {a = a} m) (B.under n) (C.under o))
    (variable-law : ∀ {Γ Δ Θ a} {m : A.Map Γ Δ} {n : B.Map Δ Θ} {o : C.Map Γ Θ} →
      Rel m n o → (v : L.Var Γ a) → B.Apply.expr n (A.slot m v) ≡ C.slot o v) where

    mutual
      form : ∀ {m : A.Map Γ Δ} {n : B.Map Δ Θ} {o : C.Map Γ Θ} → Rel m n o → (c : FormCode Γ a) →
        B.Apply.form n (A.Apply.form m c) ≡ C.Apply.form o c
      form h nameC = refl
      form h (replyC k) = cong replyC (expr h k)
      form h (piC A B) = cong₂ piC (form h A) (form (step h) B)
      form h (sigmaC A B) = cong₂ sigmaC (form h A) (form (step h) B)

      expr : ∀ {m : A.Map Γ Δ} {n : B.Map Δ Θ} {o : C.Map Γ Θ} → Rel m n o → (c : ExprCode Γ a) →
        B.Apply.expr n (A.Apply.expr m c) ≡ C.Apply.expr o c
      expr h (varC v) = variable-law h v
      expr h (lamC A t) = cong₂ lamC (form h A) (expr (step h) t)
      expr h (appC f x) = cong₂ appC (expr h f) (expr h x)
      expr h (pairC B x y) i = pairC (form (step h) B i) (expr h x i) (expr h y i)
      expr h (firstC t) = cong firstC (expr h t)
      expr h (secondC t) = cong secondC (expr h t)
      expr h (asC t A) = cong₂ asC (expr h t) (form h A)

module RenRen where
  Rel : L.Ren Γ Δ → L.Ren Δ Θ → L.Ren Γ Θ → Type
  Rel {Γ = Γ} r s t = ∀ {a} (v : L.Var Γ a) → s (r v) ≡ t v

  under : ∀ {r : L.Ren Γ Δ} {s : L.Ren Δ Θ} {t : L.Ren Γ Θ} →
    Rel r s t → Rel (L.liftR {A = a} r) (L.liftR s) (L.liftR t)
  under h L.vz = refl
  under h (L.vs v) = cong L.vs (h v)

  open Fusion.By ren ren ren Rel under (λ h v → cong varC (h v)) public

  wk-natural : (r : L.Ren Γ Δ) (t : ExprCode Γ b) →
    Tr.Ren.expr (L.liftR {A = a} r) (Tr.Ren.expr L.wk t) ≡ Tr.Ren.expr L.wk (Tr.Ren.expr r t)
  wk-natural {a = a} r t = expr {m = L.wk} {n = L.liftR r} {o = λ v → L.vs (r v)} (λ v → refl) t ∙
    sym (expr {m = r} {n = L.wk} {o = λ v → L.vs (r v)} (λ v → refl) t)

module RenSub where
  Rel : L.Ren Γ Δ → Tr.Sub Δ Θ → Tr.Sub Γ Θ → Type
  Rel {Γ = Γ} r σ τ = ∀ {a} (v : L.Var Γ a) → σ (r v) ≡ τ v

  under : ∀ {r : L.Ren Γ Δ} {σ : Tr.Sub Δ Θ} {τ : Tr.Sub Γ Θ} →
    Rel r σ τ → Rel (L.liftR {A = a} r) (Tr.lift σ) (Tr.lift τ)
  under h L.vz = refl
  under h (L.vs v) = cong (Tr.Ren.expr L.wk) (h v)

  open Fusion.By ren sub sub Rel under (λ h v → h v) public

module SubRen where
  Rel : Tr.Sub Γ Δ → L.Ren Δ Θ → Tr.Sub Γ Θ → Type
  Rel {Γ = Γ} σ r τ = ∀ {a} (v : L.Var Γ a) → Tr.Ren.expr r (σ v) ≡ τ v

  under : ∀ {σ : Tr.Sub Γ Δ} {r : L.Ren Δ Θ} {τ : Tr.Sub Γ Θ} →
    Rel σ r τ → Rel (Tr.lift {a = a} σ) (L.liftR r) (Tr.lift τ)
  under h L.vz = refl
  under {σ = σ} {r} h (L.vs v) = RenRen.wk-natural r (σ v) ∙ cong (Tr.Ren.expr L.wk) (h v)

  open Fusion.By sub ren sub Rel under (λ h v → h v) public

wk-natural : (σ : Tr.Sub Γ Δ) (t : ExprCode Γ b) →
  Tr.Move.expr (Tr.lift {a = a} σ) (Tr.Ren.expr L.wk t) ≡ Tr.Ren.expr L.wk (Tr.Move.expr σ t)
wk-natural σ t = RenSub.expr {m = L.wk} {n = Tr.lift σ} {o = λ v → Tr.Ren.expr L.wk (σ v)} (λ v → refl) t
  ∙ sym (SubRen.expr {m = σ} {n = L.wk} {o = λ v → Tr.Ren.expr L.wk (σ v)} (λ v → refl) t)

module SubSub where
  Rel : Tr.Sub Γ Δ → Tr.Sub Δ Θ → Tr.Sub Γ Θ → Type
  Rel {Γ = Γ} σ τ υ = ∀ {a} (v : L.Var Γ a) → Tr.Move.expr τ (σ v) ≡ υ v

  under : ∀ {σ : Tr.Sub Γ Δ} {τ : Tr.Sub Δ Θ} {υ : Tr.Sub Γ Θ} →
    Rel σ τ υ → Rel (Tr.lift {a = a} σ) (Tr.lift τ) (Tr.lift υ)
  under h L.vz = refl
  under {σ = σ} {τ} h (L.vs v) = wk-natural τ (σ v) ∙ cong (Tr.Ren.expr L.wk) (h v)

  open Fusion.By sub sub sub Rel under (λ h v → h v) public

id : Tr.Sub Γ Γ
id = varC

then : Tr.Sub Γ Δ → Tr.Sub Δ Θ → Tr.Sub Γ Θ
then σ τ v = Tr.Move.expr τ (σ v)

expr-comp : (σ : Tr.Sub Γ Δ) (τ : Tr.Sub Δ Θ) (t : ExprCode Γ a) →
  Tr.Move.expr τ (Tr.Move.expr σ t) ≡ Tr.Move.expr (then σ τ) t
expr-comp σ τ = SubSub.expr {m = σ} {n = τ} {o = then σ τ} (λ v → refl)

form-comp : (σ : Tr.Sub Γ Δ) (τ : Tr.Sub Δ Θ) (A : FormCode Γ a) →
  Tr.Move.form τ (Tr.Move.form σ A) ≡ Tr.Move.form (then σ τ) A
form-comp σ τ = SubSub.form {m = σ} {n = τ} {o = then σ τ} (λ v → refl)

Identity : Tr.Sub Γ Γ → Type
Identity {Γ = Γ} σ = ∀ {a} (v : L.Var Γ a) → σ v ≡ varC v

under-id : ∀ {σ : Tr.Sub Γ Γ} → Identity σ → Identity (Tr.lift {a = a} σ)
under-id h L.vz = refl
under-id h (L.vs v) = cong (Tr.Ren.expr L.wk) (h v)

mutual
  form-id : {σ : Tr.Sub Γ Γ} → Identity σ → (A : FormCode Γ a) → Tr.Move.form σ A ≡ A
  form-id h nameC = refl
  form-id h (replyC k) = cong replyC (expr-id h k)
  form-id h (piC A B) = cong₂ piC (form-id h A) (form-id (under-id h) B)
  form-id h (sigmaC A B) = cong₂ sigmaC (form-id h A) (form-id (under-id h) B)

  expr-id : {σ : Tr.Sub Γ Γ} → Identity σ → (t : ExprCode Γ a) → Tr.Move.expr σ t ≡ t
  expr-id h (varC v) = h v
  expr-id h (lamC A t) = cong₂ lamC (form-id h A) (expr-id (under-id h) t)
  expr-id h (appC f x) = cong₂ appC (expr-id h f) (expr-id h x)
  expr-id h (pairC B x y) i = pairC (form-id (under-id h) B i) (expr-id h x i) (expr-id h y i)
  expr-id h (firstC t) = cong firstC (expr-id h t)
  expr-id h (secondC t) = cong secondC (expr-id h t)
  expr-id h (asC t A) = cong₂ asC (expr-id h t) (form-id h A)

left-unit : (σ : Tr.Sub Γ Δ) → Path (Tr.Sub Γ Δ) (then id σ) σ
left-unit σ = refl

right-unit : (σ : Tr.Sub Γ Δ) → Path (Tr.Sub Γ Δ) (then σ id) σ
right-unit σ i v = expr-id {σ = id} (λ v → refl) (σ v) i

assoc : (σ : Tr.Sub Γ Δ) (τ : Tr.Sub Δ Θ) (υ : Tr.Sub Θ Ξ) →
  Path (Tr.Sub Γ Ξ) (then (then σ τ) υ) (then σ (then τ υ))
assoc σ τ υ i v = expr-comp τ υ (σ v) i
