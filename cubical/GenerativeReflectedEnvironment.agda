{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeReflectedEnvironment where

open import Cubical.Foundations.Prelude
import PureLambdaSyntax as L
import GenerativeGroundOwnership as O
import ReflectedRequestSubstitution as Ref

-- A field of a source telescope is represented by an actual reflected
-- program in an arbitrary ambient reflected context. Each warrant's type
-- names precisely the program for its declared owner.
module For {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module N = Ref.For Atom Edge
  module R = N.S

  record Fields {Γ : L.Ctx} (s : O.Layout Γ) (Ω : R.Con) : Type ℓ where
    constructor fields
    field
      address : L.Var Γ L.key → R.Key Ω
      grant : (v : L.Var Γ L.ticket) → R.Tm Ω (R.reply (address (O.owner s v)))
  open Fields

  pull : ∀ {Γ s Ω Ψ} → Fields {Γ} s Ω → R.Sub Ψ Ω → Fields s Ψ
  pull e σ = fields (λ v → R.at (address e v) σ) (λ v → N.ticket _ σ (grant e v))

  declare-key : ∀ {Γ s Ω} → Fields {Γ} s Ω → Fields (O.key s) (R.names Ω)
  declare-key e .address L.vz = R.last
  declare-key e .address (L.vs v) = R.at (address e v) R.drop-name
  declare-key e .grant (L.vs v) = N.ticket _ R.drop-name (grant e v)

  declare-grant : ∀ {Γ s Ω} (e : Fields {Γ} s Ω) (k : L.Var Γ L.key) →
    Fields (O.ticket s k) (Ω R.▻ R.reply (address e k))
  declare-grant e k .address (L.vs v) = R.at (address e v) R.drop
  declare-grant e k .grant L.vz = N.cast (R.reply-pull (address e k) R.drop) R.var
  declare-grant e k .grant (L.vs v) = N.ticket _ R.drop (grant e v)

  chart : ∀ {Γ} (s : O.Layout Γ) → Σ[ Ω ∈ R.Con ] Fields s Ω
  chart O.root = R.empty , fields (λ ()) (λ ())
  chart (O.key s) = R.names (fst (chart s)) , declare-key (snd (chart s))
  chart (O.ticket s k) = (fst (chart s) R.▻ R.reply (address (snd (chart s)) k)) , declare-grant (snd (chart s)) k
