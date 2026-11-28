{-# OPTIONS --cubical --safe --guardedness #-}
module DependentInterface where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaSyntax as L
import PureLambdaDenotation as Denotation

-- A displayed context remembers everything the environment knows at this cut.
-- Only its arity environment is available to the written program. Families can
-- depend both on the value being checked and on the supplied world/evidence.
module Model {ℓ : Level} (Key Ticket : Type ℓ) where
  module D = Denotation.Model Key Ticket

  record Context (Γ : L.Ctx) : Type (ℓ-suc ℓ) where
    constructor context
    field
      World : Type ℓ
      env : World → D.Env Γ
  open Context public

  private variable
    Γ Δ Θ : L.Ctx
    a b c : L.Ty
    Ω : Context Γ
    Ψ : Context Δ
    Ξ : Context Θ

  Family : Context Γ → L.Ty → Type (ℓ-suc ℓ)
  Family Ω a = World Ω → D.Val a → Type ℓ

  Evidence : ∀ {Ω : Context Γ} → Family Ω a → L.Term Γ a → Type ℓ
  Evidence {Ω = Ω} A t = (γ : World Ω) → A γ (D.eval t (env Ω γ))

  Typed : ∀ {Ω : Context Γ} → Family Ω a → Type ℓ
  Typed {Γ = Γ} {a = a} {Ω = Ω} A = Σ (L.Term Γ a) (Evidence {Ω = Ω} A)

  extend : (Ω : Context Γ) → Family Ω a → Context (Γ L.▻ a)
  extend {a = a} Ω A = context
    (Σ (World Ω) λ γ → Σ (D.Val a) (A γ))
    (λ { (γ , x , h) → D.extend (env Ω γ) x })

  Pi : (A : Family Ω a) → Family (extend Ω A) b → Family Ω (a L.⇒ b)
  Pi {a = a} A B γ f = (x : D.Val a) (h : A γ x) → B (γ , x , h) (f x)

  Sum : (A : Family Ω a) → Family (extend Ω A) b → Family Ω (a L.⊗ b)
  Sum A B γ xy = Σ (A γ (fst xy)) λ h → B (γ , fst xy , h) (snd xy)

  at : ∀ {Ω : Context Γ} {A : Family Ω a} → Family (extend Ω A) b →
    Typed {Ω = Ω} A → Family Ω b
  at {Ω = Ω} B (t , h) γ y = B (γ , D.eval t (env Ω γ) , h γ) y

  bind : ∀ {Ω : Context Γ} {A : Family Ω a} {B : Family (extend Ω A) b} →
    Typed {Ω = extend Ω A} B → Typed {Ω = Ω} (Pi {Ω = Ω} A B)
  bind (b , h) = L.lam b , λ γ x hx → h (γ , x , hx)

  call : ∀ {Ω : Context Γ} {A : Family Ω a} {B : Family (extend Ω A) b} →
    Typed {Ω = Ω} (Pi {Ω = Ω} A B) → (x : Typed {Ω = Ω} A) →
    Typed {Ω = Ω} (at {Ω = Ω} {A = A} B x)
  call (f , h) (x , hx) = L.app f x , λ γ → h γ _ (hx γ)

  pack : ∀ {Ω : Context Γ} {A : Family Ω a} {B : Family (extend Ω A) b} →
    (x : Typed {Ω = Ω} A) → Typed {Ω = Ω} (at {Ω = Ω} {A = A} B x) →
    Typed {Ω = Ω} (Sum {Ω = Ω} A B)
  pack (x , hx) (y , hy) = L.pairT x y , λ γ → hx γ , hy γ

  first : ∀ {Ω : Context Γ} {A : Family Ω a} {B : Family (extend Ω A) b} →
    Typed {Ω = Ω} (Sum {Ω = Ω} A B) → Typed {Ω = Ω} A
  first (p , h) = L.firstT p , λ γ → fst (h γ)

  second : ∀ {Ω : Context Γ} {A : Family Ω a} {B : Family (extend Ω A) b} →
    (p : Typed {Ω = Ω} (Sum {Ω = Ω} A B)) →
    Typed {Ω = Ω} (at {Ω = Ω} {A = A} B (first {Ω = Ω} {A = A} {B = B} p))
  second (p , h) = L.secondT p , λ γ → snd (h γ)

  weaken : ∀ {Ω : Context Γ} {A : Family Ω a} → Family Ω b → Family (extend Ω A) b
  weaken B (γ , x , h) = B γ

  newest : ∀ {Ω : Context Γ} (A : Family Ω a) →
    Typed {Ω = extend Ω A} (weaken {Ω = Ω} {A = A} A)
  newest A = L.var L.vz , λ γ → snd (snd γ)

  -- The raw arity substitution, the whole cut map, and their equality at
  -- variables travel together. The cut map also carries local evidence.
  record Map {Γ Δ : L.Ctx} (Ω : Context Γ) (Ψ : Context Δ) : Type ℓ where
    constructor map
    field
      syntax-map : L.Sub Γ Δ
      on : World Ψ → World Ω
      tracks : ∀ δ → Path (D.Env Γ) (D.subEnv syntax-map (env Ψ δ)) (env Ω (on δ))
  open Map public

  pull : Map Ω Ψ → Family Ω a → Family Ψ a
  pull θ A δ = A (on θ δ)

  value-sub : (θ : Map Ω Ψ) (t : L.Term _ a) (δ : World Ψ) →
    D.eval (L.substT (syntax-map θ) t) (env Ψ δ) ≡ D.eval t (env Ω (on θ δ))
  value-sub {Ψ = Ψ} θ t δ = D.substitution (syntax-map θ) t (env Ψ δ) ∙ cong (D.eval t) (tracks θ δ)

  substitute : ∀ {Ω : Context Γ} {Ψ : Context Δ} {A : Family Ω a} →
    (θ : Map Ω Ψ) → Typed {Ω = Ω} A → Typed {Ω = Ψ} (pull θ A)
  substitute {A = A} θ (t , h) = L.substT (syntax-map θ) t ,
    λ δ → subst (A (on θ δ)) (sym (value-sub θ t δ)) (h (on θ δ))

  weaken-term : ∀ {Ω : Context Γ} {A : Family Ω a} (B : Family Ω b) →
    Typed {Ω = Ω} B → Typed {Ω = extend Ω A} (weaken {Ω = Ω} {A = A} B)
  weaken-term {Ω = Ω} B (t , h) = L.rename L.wk t ,
    λ { (γ , x , z) → subst (B γ) (sym (D.rename-eval L.wk t (D.extend (env Ω γ) x))) (h γ) }

  identity : Map Ω Ω
  identity = map L.idS (λ γ → γ) (λ γ → refl)

  compose : Map Ω Ψ → Map Ψ Ξ → Map Ω Ξ
  compose θ τ = map (λ v → L.substT (syntax-map τ) (syntax-map θ v))
    (λ δ → on θ (on τ δ)) (λ δ i v →
      (value-sub τ (syntax-map θ v) δ ∙ (λ j → tracks θ (on τ δ) j v)) i)

  private
    env-path : ∀ {Γ} {g d : D.Env Γ} → (∀ {a} (v : L.Var Γ a) → g v ≡ d v) → Path (D.Env Γ) g d
    env-path matches i v = matches v i

  section : ∀ {Ω : Context Γ} {A : Family Ω a} →
    Typed {Ω = Ω} A → Map (extend Ω A) Ω
  section {Ω = Ω} (t , h) = map (L.single t) (λ γ → γ , D.eval t (env Ω γ) , h γ)
    (λ γ → env-path λ { L.vz → refl ; (L.vs v) → refl })

  projection : ∀ {Ω : Context Γ} (A : Family Ω a) → Map Ω (extend Ω A)
  projection A = map (λ v → L.var (L.vs v)) fst (λ δ → refl)
