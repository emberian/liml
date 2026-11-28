{-# OPTIONS --cubical --safe --guardedness #-}
module DependentIntrinsicTelescope where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import PureLambdaSyntax as L
import DependentInterfaceSyntax

-- A seed names the cut at which an author starts. Each written binder stores
-- its generating parent and its formation proof. Interpreting the telescope
-- into a semantic cut forgets that information.
module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module S = DependentInterfaceSyntax.Language K T Answers
  module I = S.I

  mutual
    data Tel : Type (ℓ-suc ℓ) where
      seed : ∀ {Γ} → I.Context Γ → Tel
      child : (t : Tel) {a : L.Ty} {A : I.Family (cut t) a} → Form t A → Tel

    scope : Tel → L.Ctx
    scope (seed {Γ} Ω) = Γ
    scope (child t {a} F) = scope t L.▻ a

    cut : (t : Tel) → I.Context (scope t)
    cut (seed Ω) = Ω
    cut (child t {A = A} F) = I.extend (cut t) A

    data Form : (t : Tel) → ∀ {a} → I.Family (cut t) a → Type (ℓ-suc ℓ) where
      name : ∀ {t} → Form t (S.Name (cut t))
      reply : ∀ {t k} → Expr t (S.Name (cut t)) k → Form t (S.Reply (cut t) k)
      pi : ∀ {t a b} {A : I.Family (cut t) a} {B : I.Family (I.extend (cut t) A) b}
        (F : Form t A) → Form (child t F) B → Form t (I.Pi {Ω = cut t} A B)
      sigma : ∀ {t a b} {A : I.Family (cut t) a} {B : I.Family (I.extend (cut t) A) b}
        (F : Form t A) → Form (child t F) B → Form t (I.Sum {Ω = cut t} A B)
      at-form : ∀ {t a b} {A : I.Family (cut t) a} {B : I.Family (I.extend (cut t) A) b} {x}
        (F : Form t A) → Form (child t F) B → Expr t A x →
        Form t (I.at {Ω = cut t} {A = A} B x)
      -- A weakening is an operation on an actual parent and child.
      weakened : ∀ {s a b} {A : I.Family (cut s) a} {B : I.Family (cut s) b}
        (F : Form s A) (H : Form s B) →
        Form (child s H) (I.weaken {Ω = cut s} {A = B} A)

    data Expr : (t : Tel) → ∀ {a} (A : I.Family (cut t) a) → I.Typed {Ω = cut t} A → Type (ℓ-suc ℓ) where
      top : ∀ {t a} {A : I.Family (cut t) a} (F : Form t A) →
        Expr (child t F) (I.weaken {Ω = cut t} {A = A} A) (I.newest {Ω = cut t} A)
      wk : ∀ {t a b} {A : I.Family (cut t) a} {B : I.Family (cut t) b} {x}
        (H : Form t B) → Expr t A x →
        Expr (child t H) (I.weaken {Ω = cut t} {A = B} A) (I.weaken-term {Ω = cut t} {A = B} A x)
      lam : ∀ {t a b} {A : I.Family (cut t) a} {B : I.Family (I.extend (cut t) A) b} {y}
        (F : Form t A) → Expr (child t F) B y →
        Expr t (I.Pi {Ω = cut t} A B) (I.bind {Ω = cut t} {A = A} {B = B} y)
      app : ∀ {t a b} {A : I.Family (cut t) a} {B : I.Family (I.extend (cut t) A) b} {f x}
        (F : Form t A) → Form (child t F) B → Expr t (I.Pi {Ω = cut t} A B) f → Expr t A x →
        Expr t (I.at {Ω = cut t} {A = A} B x) (I.call {Ω = cut t} {A = A} {B = B} f x)
      pair : ∀ {t a b} {A : I.Family (cut t) a} {B : I.Family (I.extend (cut t) A) b} {x y}
        (F : Form t A) → Form (child t F) B → Expr t A x → Expr t (I.at {Ω = cut t} {A = A} B x) y →
        Expr t (I.Sum {Ω = cut t} A B) (I.pack {Ω = cut t} {A = A} {B = B} x y)
      first : ∀ {t a b} {A : I.Family (cut t) a} {B : I.Family (I.extend (cut t) A) b} {p}
        (F : Form t A) → Expr t (I.Sum {Ω = cut t} A B) p →
        Expr t A (I.first {Ω = cut t} {A = A} {B = B} p)
      second : ∀ {t a b} {A : I.Family (cut t) a} {B : I.Family (I.extend (cut t) A) b} {p}
        (F : Form t A) → Form (child t F) B → Expr t (I.Sum {Ω = cut t} A B) p →
        Expr t (I.at {Ω = cut t} {A = A} B (I.first {Ω = cut t} {A = A} {B = B} p))
          (I.second {Ω = cut t} {A = A} {B = B} p)

  empty-env : I.D.Env L.∅
  empty-env ()

  root : Tel
  root = seed (I.context Unit* (λ _ → empty-env))

  mutual
    forget-form : ∀ {t a} {A : I.Family (cut t) a} → Form t A → S.Form (cut t) A
    forget-form name = S.name
    forget-form (reply k) = S.reply (forget-expr k)
    forget-form (pi F H) = S.pi (forget-form F) (forget-form H)
    forget-form (sigma F H) = S.sigma (forget-form F) (forget-form H)
    forget-form (at-form F H x) = S.at-form (forget-form H) (forget-expr x)
    forget-form (weakened F H) = S.weaken-form (forget-form F) (forget-form H)

    forget-expr : ∀ {t a} {A : I.Family (cut t) a} {x} → Expr t A x → S.Expr (cut t) A x
    forget-expr (top F) = S.top (forget-form F)
    forget-expr (wk F x) = S.wk (forget-form F) (forget-expr x)
    forget-expr (lam F y) = S.lam (forget-form F) (forget-expr y)
    forget-expr (app {t} {A = A} {B} F H f x) = S.app {Ω = cut t} {A = A} {B = B}
      (forget-form H) (forget-expr f) (forget-expr x)
    forget-expr (pair {t} {A = A} {B} F H x y) = S.pair {Ω = cut t} {A = A} {B = B}
      (forget-form H) (forget-expr x) (forget-expr y)
    forget-expr (first {t} {A = A} {B} F z) = S.first {Ω = cut t} {A = A} {B = B}
      (forget-form F) (forget-expr z)
    forget-expr (second {t} {A = A} {B} F H z) = S.second {Ω = cut t} {A = A} {B = B}
      (forget-form F) (forget-form H) (forget-expr z)

  formation : ∀ {t a} {A : I.Family (cut t) a} {x} → Expr t A x → Form t A
  formation (top F) = weakened F F
  formation (wk F x) = weakened (formation x) F
  formation (lam F y) = pi F (formation y)
  formation (app F H f x) = at-form F H x
  formation (pair F H x y) = sigma F H
  formation (first F z) = F
  formation (second {A = A} {B} F H z) = at-form F H (first {A = A} {B = B} F z)

  parent : Tel → Tel
  parent (seed Ω) = seed Ω
  parent (child t F) = t

  project : (t : Tel) → I.World (cut t) → I.World (cut (parent t))
  project (seed Ω) γ = γ
  project (child t F) (γ , _ , _) = γ

  ancestor : ℕ → Tel → Tel
  ancestor zero t = t
  ancestor (suc k) t = ancestor k (parent t)

  project-to : (k : ℕ) (t : Tel) → I.World (cut t) → I.World (cut (ancestor k t))
  project-to zero t γ = γ
  project-to (suc k) t γ = project-to k (parent t) (project t γ)

  -- Changing a presented telescope gives a commuting projection square at
  -- every depth, for any value, proof, or closed observation of the ancestor.
  ancestor-worlds : (k : ℕ) {s t : Tel} (p : s ≡ t)
    {x : I.World (cut s)} {y : I.World (cut t)} →
    PathP (λ i → I.World (cut (p i))) x y →
    PathP (λ i → I.World (cut (ancestor k (p i)))) (project-to k s x) (project-to k t y)
  ancestor-worlds k p h i = project-to k (p i) (h i)

  ancestral-evidence : (k : ℕ) {s t : Tel} (p : s ≡ t)
    {x : I.World (cut s)} {y : I.World (cut t)} (h : PathP (λ i → I.World (cut (p i))) x y)
    (B : (z : Tel) → I.World (cut z) → Type ℓ) →
    B (ancestor k s) (project-to k s x) ≃ B (ancestor k t) (project-to k t y)
  ancestral-evidence k p h B = pathToEquiv (λ i → B (ancestor k (p i)) (ancestor-worlds k p h i))


