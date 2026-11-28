{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedCellularSignature where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_; equivΠCod)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
import ReflectedCalculus as Ref

-- A cut supplies generator and relation types, with one named step on each
-- side of each relation. No truncation is imposed on the generated fiber.
module Cells {g f} (G : Type g) (R : Type f) (s n w e : R → G) where
  data Space : Type (ℓ-max g f) where
    point : Space
    step : G → point ≡ point
    face : (r : R) → Square (step (s r)) (step (n r)) (step (w r)) (step (e r))

  record Method {p} (P : Space → Type p) : Type (ℓ-max p (ℓ-max g f)) where
    constructor method
    field
      at-point : P point
      on-step : (g : G) → PathP (λ j → P (step g j)) at-point at-point
      on-face : (r : R) → SquareP (λ i j → P (face r i j))
        (on-step (s r)) (on-step (n r)) (on-step (w r)) (on-step (e r))

  open Method public

  execute : ∀ {p} {P : Space → Type p} → Method P → (z : Space) → P z
  execute m point = at-point m
  execute m (step g j) = on-step m g j
  execute m (face r i j) = on-face m r i j

  inspect : ∀ {p} {P : Space → Type p} → ((z : Space) → P z) → Method P
  inspect h = method (h point) (λ g j → h (step g j)) (λ r i j → h (face r i j))

  recovers : ∀ {p} {P : Space → Type p} (h : (z : Space) → P z) (z : Space) →
    execute (inspect h) z ≡ h z
  recovers h point = refl
  recovers h (step g i) = refl
  recovers h (face r i j) = refl

  sections : ∀ {p} (P : Space → Type p) → ((z : Space) → P z) ≃ Method P
  sections P = isoToEquiv (iso inspect execute (λ _ → refl) (λ h → funExt (recovers h)))

module Language {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module L = Ref.Syntax Atom Edge

  -- Vertices, step and face parameters are user-written *types of the
  -- reflected calculus*. Each side is a checked term with the vertex
  -- and the chosen face in scope. It can depend on both bindings.
  record Declaration (Γ : L.Con) : Type ℓ where
    constructor present
    field
      vertices : L.Ty Γ
      steps faces : L.Ty (Γ L.▻ vertices)
    Boundary = L.Tm ((Γ L.▻ vertices) L.▻ faces) (L.pull steps L.weaken)
    field
      south north west east : Boundary
  open Declaration public

  -- Sealing retains the source telescope and its written argument map.
  -- This representation permits substitution without selecting a normal
  -- form or erasing a route occurring in the telescope.
  record Code (Δ : L.Con) : Type ℓ where
    constructor seal
    field
      {scope} : L.Con
      declaration : Declaration scope
      arguments : L.Sub Δ scope
  open Code public

  publish : ∀ {Γ} → Declaration Γ → Code Γ
  publish d = seal d L.ident

  pull : ∀ {Γ Δ} → L.Sub Δ Γ → Code Γ → Code Δ
  pull σ (seal d ρ) = seal d (L.comp ρ σ)

  pull-id : ∀ {Γ} (c : Code Γ) → pull L.ident c ≡ c
  pull-id (seal d ρ) = cong (seal d) (L.sub-idʳ ρ)

  pull-compose : ∀ {Γ Δ Θ} (σ : L.Sub Δ Γ) (τ : L.Sub Θ Δ) (c : Code Γ) →
    pull τ (pull σ c) ≡ pull (L.comp σ τ) c
  pull-compose σ τ (seal d ρ) = cong (seal d) (L.sub-assoc ρ σ τ)

  module Model {m} (X : Type m) (F : X → Type m) (policy : X → X → X)
    (atm : Atom → X) (edge : ∀ a b → Edge a b → atm a ≡ atm b) where
    module M = L.Model X F policy atm edge

    module At {Δ} (c : Code Δ) (δ : M.Env Δ) where
      d = declaration c
      γ = M.env (arguments c) δ
      Vertex = M.El (vertices d) γ

      module Fiber (v : Vertex) where
        Step = M.El (steps d) (γ , v)
        Face = M.El (faces d) (γ , v)
        side : Boundary d → Face → Step
        side t r = M.val t ((γ , v) , r)
        open Cells Step Face (side (south d)) (side (north d))
          (side (west d)) (side (east d)) public

      Total = Σ Vertex Fiber.Space

      -- Methods are *semantic* eliminator clauses. The declaration at c
      -- is fully written source. This classification constrains every
      -- implementation of a handler, including its entire space of proofs.
      methods : ∀ {p} (P : Total → Type p) →
        ((z : Total) → P z) ≃ ((v : Vertex) → Fiber.Method v (λ z → P (v , z)))
      methods P = isoToEquiv (iso (λ h v z → h (v , z)) (λ h z → h (fst z) (snd z))
        (λ _ → refl) (λ _ → refl)) ∙ₑ equivΠCod (λ v → Fiber.sections v (λ z → P (v , z)))
        where open import Cubical.Foundations.Equiv using (_∙ₑ_)

    -- Pulling the sealed source runs the original declaration with the
    -- substituted environment. This includes the evaluated four boundaries.
    base-change : ∀ {Γ Δ} (σ : L.Sub Δ Γ) (c : Code Γ) (δ : M.Env Δ) →
      At.Total (pull σ c) δ ≡ At.Total c (M.env σ δ)
    base-change σ (seal d ρ) δ = refl

    method-change : ∀ {p Γ Δ} (σ : L.Sub Δ Γ) (c : Code Γ) (δ : M.Env Δ)
      (P : At.Total c (M.env σ δ) → Type p) →
      At.methods (pull σ c) δ P ≡ At.methods c (M.env σ δ) P
    method-change σ (seal d ρ) δ P = refl
