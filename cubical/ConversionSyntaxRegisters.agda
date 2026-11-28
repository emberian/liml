{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxRegisters where

open import Cubical.Foundations.Prelude hiding (Sub)
import ConversionSyntaxReflected as C
import ReflectedRelationBase as B

-- The indices describe a register in every ground at once. An instruction
-- can only construct a value by the displayed first-order constructors.
-- In particular there is no constructor for an arbitrary semantic value.
module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) (m : Level) where
  module Src = C.Source Atom Edge
  module O = B.Over Atom Edge
  module S = O.S

  Gnd = O.Ground m
  universe = ℓ-max ℓ (ℓ-suc m)
  Scope = Gnd → Type m
  Ty : Scope → Type universe
  Ty Ω = (G : Gnd) → Ω G → Type m
  Val : ∀ {Ω} → Ty Ω → Type universe
  Val {Ω} A = (G : Gnd) (row : Ω G) → A G row
  Root : S.Con → Scope
  Root Γ G = O.Sem.Env G Γ
  Frame : (Ω : Scope) → S.Con → Ty Ω
  Frame Ω Γ G _ = Root Γ G
  Clock : (Ω : Scope) → Ty Ω
  Clock Ω G _ = O.Ground.World G
  Extend : (Ω : Scope) → Ty Ω → Scope
  Extend Ω A G = Σ (Ω G) (A G)
  Result : Scope → Type universe
  Result Ω = (G : Gnd) → Ω G → O.Ground.World G → Type m

  Map : Scope → Scope → Type universe
  Map Θ Ω = (G : Gnd) → Θ G → Ω G
  idM : ∀ {Ω} → Map Ω Ω
  idM _ row = row
  _∘m_ : ∀ {Ω Θ Ξ} → Map Θ Ω → Map Ξ Θ → Map Ξ Ω
  (π ∘m σ) G row = π G (σ G row)
  pop : ∀ {Ω A} → Map (Extend Ω A) Ω
  pop _ = fst

  data Extension (Ω : Scope) : (Θ : Scope) → Map Θ Ω → Type universe where
    same : Extension Ω Ω idM
    later : ∀ {Θ π} {A : Ty Θ} → Extension Ω Θ π → Extension Ω (Extend Θ A) (π ∘m pop)

  further : ∀ {Ω Θ Ξ π σ} → Extension Ω Θ π → Extension Θ Ξ σ → Extension Ω Ξ (π ∘m σ)
  further i same = i
  further i (later j) = later (further i j)

  mutual
    data Env : (Ω : Scope) (Γ : S.Con) → Val (Frame Ω Γ) → Type universe where
      entry : (Γ : S.Con) → Env (Root Γ) Γ idM
      project : ∀ {Ω Γ Δ γ} → (σ : S.Sub Γ Δ) → Env Ω Γ γ
        → Env Ω Δ (λ G row → O.Sem.env G σ (γ G row))
      save : ∀ {Ω A Γ γ} → Env Ω Γ γ → Env (Extend Ω A) Γ (γ ∘m pop)
      named : ∀ {Ω Γ γ x} → Env Ω Γ γ → Register Ω (Clock Ω) x
        → Env Ω (S.names Γ) (λ G row → γ G row , x G row)
      local : ∀ {Ω Γ a γ v} (e : Env Ω Γ γ)
        → Register Ω (λ G row → O.Sem.El G a (γ G row)) v
        → Env Ω (Γ S.▻ a) (λ G row → γ G row , v G row)

    data Register : (Ω : Scope) (A : Ty Ω) → Val A → Type universe where
      newest : ∀ {Ω A} → Register (Extend Ω A) (λ G row → A G (fst row)) (λ _ → snd)
      older : ∀ {Ω A B v} → Register Ω B v
        → Register (Extend Ω A) (λ G row → B G (fst row)) (λ G row → v G (fst row))
      from-key : ∀ {Ω Γ γ} (e : Env Ω Γ γ) (q : S.Key Γ)
        → Register Ω (Clock Ω) (λ G row → O.Sem.val-key G q (γ G row))
      from-term : ∀ {Ω Γ a γ} (e : Env Ω Γ γ) (t : S.Tm Γ a)
        → Register Ω (λ G row → O.Sem.El G a (γ G row)) (λ G row → O.Sem.val G t (γ G row))

  retain : ∀ {Ω Θ π Γ γ} → Extension Ω Θ π → Env Ω Γ γ → Env Θ Γ (γ ∘m π)
  retain same e = e
  retain (later i) e = save (retain i e)
