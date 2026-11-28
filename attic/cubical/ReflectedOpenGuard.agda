{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedOpenGuard where

open import Cubical.Foundations.Prelude hiding (Sub; empty; comp)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Bool.Properties using (isSetBool)
import ReflectedRelationBase

module For {ℓ} (Name : Type ℓ) (Edge : Name → Name → Type ℓ) where
  module O = ReflectedRelationBase.Over Name Edge
  open O.S

  -- A witness identifies exactly which old reflected type lies above Bool.
  -- Old terms of that type can now be tested wherever an environment
  -- substitution is supplied. The two sorts remain distinct in the old syntax.
  data OverBool : ∀ {Γ} → Ty Γ → Type ℓ where
    here : ∀ {Γ} → OverBool (bool Γ)
    along : ∀ {Γ Δ} {a : Ty Γ} → OverBool a → (σ : Sub Δ Γ) → OverBool (pull a σ)

  data Test (Γ : Con) : Type ℓ where
    observe : ∀ {Θ} {a : Ty Θ} → OverBool a → Tm Θ a → Sub Γ Θ → Test Γ

  old : ∀ {Γ} → Tm Γ (bool Γ) → Test Γ
  old b = observe here b ident

  variable-test : ∀ {Γ} → Test (Γ ▻ bool Γ)
  variable-test = observe (along here drop) var ident

  rebase : ∀ {Γ Δ} → Test Γ → Sub Δ Γ → Test Δ
  rebase (observe w b σ) τ = observe w b (comp σ τ)

  unit : ∀ {Γ} (a : Test Γ) → rebase a ident ≡ a
  unit (observe w b σ) = cong (observe w b) (sub-idʳ σ)

  compose : ∀ {Γ Δ Θ} (a : Test Γ) (σ : Sub Δ Γ) (τ : Sub Θ Δ) →
    rebase (rebase a σ) τ ≡ rebase a (comp σ τ)
  compose (observe w b ρ) σ τ = cong (observe w b) (sub-assoc ρ σ τ)

  -- Only pure Boolean connectives are short-circuited. An atomic test
  -- can read an arbitrary old typed term at its indicated environment.
  data Formula (Γ : Con) : Type ℓ where
    lit : Bool → Formula Γ
    atom : Test Γ → Formula Γ
    if′ : Formula Γ → Formula Γ → Formula Γ → Formula Γ

  choose : ∀ {k} {A : Type k} → Bool → A → A → A
  choose true u v = u
  choose false u v = v

  map : ∀ {Γ Δ} → Formula Γ → Sub Δ Γ → Formula Δ
  map (lit b) σ = lit b
  map (atom a) σ = atom (rebase a σ)
  map (if′ b t f) σ = if′ (map b σ) (map t σ) (map f σ)

  map-id : ∀ {Γ} (f : Formula Γ) → map f ident ≡ f
  map-id (lit b) = refl
  map-id (atom a) = cong atom (unit a)
  map-id (if′ b t f) i = if′ (map-id b i) (map-id t i) (map-id f i)

  map-comp : ∀ {Γ Δ Θ} (f : Formula Γ) (σ : Sub Δ Γ) (τ : Sub Θ Δ) →
    map (map f σ) τ ≡ map f (comp σ τ)
  map-comp (lit b) σ τ = refl
  map-comp (atom a) σ τ = cong atom (compose a σ τ)
  map-comp (if′ b t f) σ τ i = if′ (map-comp b σ τ i) (map-comp t σ τ i) (map-comp f σ τ i)

  module At {m} (ground : O.Ground m) where
    module M = O.Sem ground

    read-value : ∀ {Γ} {a : Ty Γ} → OverBool a → (γ : M.Env Γ) → M.El a γ → Bool
    read-value here γ v = lower v
    read-value (along w σ) δ v = read-value w (M.env σ δ) v

    test : ∀ {Γ} → Test Γ → M.Env Γ → Bool
    test (observe w b σ) γ = read-value w (M.env σ γ) (M.val b (M.env σ γ))

    test-natural : ∀ {Γ Δ} (a : Test Γ) (σ : Sub Δ Γ) (δ : M.Env Δ) →
      test (rebase a σ) δ ≡ test a (M.env σ δ)
    test-natural (observe _ _ _) σ δ = refl

    truth : ∀ {Γ} → Formula Γ → M.Env Γ → Bool
    truth (lit b) γ = b
    truth (atom a) γ = test a γ
    truth (if′ b t f) γ = choose (truth b γ) (truth t γ) (truth f γ)

    natural : ∀ {Γ Δ} (f : Formula Γ) (σ : Sub Δ Γ) (δ : M.Env Δ) →
      truth (map f σ) δ ≡ truth f (M.env σ δ)
    natural (lit b) σ δ = refl
    natural (atom a) σ δ = test-natural a σ δ
    natural (if′ b t f) σ δ i = choose (natural b σ δ i) (natural t σ δ i) (natural f σ δ i)

    -- Proofs of each decision agree. This says nothing about equality
    -- of the commands selected by those decisions, or their clock paths.
    decision-is-prop : ∀ {Γ} (f : Formula Γ) (γ : M.Env Γ) (b : Bool) → isProp (truth f γ ≡ b)
    decision-is-prop f γ b = isSetBool (truth f γ) b

    last-reads-input : ∀ {Γ} (γ : M.Env Γ) (b : Bool) → test variable-test (γ , lift b) ≡ b
    last-reads-input γ b = refl
