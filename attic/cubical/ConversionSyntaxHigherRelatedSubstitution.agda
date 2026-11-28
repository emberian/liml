{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherRelatedSubstitution where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Unit.Base using (tt*)
import ConversionSyntaxHigherRelation

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  open ConversionSyntaxHigherRelation.Over Atom Edge using (module H; module I; module O)
  module L = H.L
  module T = H.T

  module For {m} (G G′ : O.Ground m) (rel : O.GroundRel G G′ m) where
    open ConversionSyntaxHigherRelation.Over.For Atom Edge G G′ rel

    -- Each implementation of a free variable can have its own source
    -- telescope. Their proof can compare arbitrary higher-order values.
    module Substitutions {Ξ Δ Θ} (s : T.Sub Ξ Δ) (u : T.Sub Ξ Θ)
      (ρ : I.Env X.Live Δ) (τ : I.Env Y.Live Θ) where
      RelatedEntries = ∀ {A} (v : L.Var Ξ A) →
        R.Related A (X.Direct.eval (s v) ρ) (Y.Direct.eval (u v) τ)

    entries : ∀ {Ξ Δ Θ} (s : T.Sub Ξ Δ) (u : T.Sub Ξ Θ) (ρ : I.Env X.Live Δ) (τ : I.Env Y.Live Θ)
      → Substitutions.RelatedEntries s u ρ τ → R.RelatedEnv Ξ (X.Direct.subEnv s ρ) (Y.Direct.subEnv u τ)
    entries {Ξ = L.ε} s u ρ τ h = tt*
    entries {Ξ = Ξ L.▻ A} s u ρ τ h =
      entries {Ξ = Ξ} (λ v → s (L.pop v)) (λ v → u (L.pop v)) ρ τ (λ v → h (L.pop v)) , h L.top

    substituted : ∀ {Ξ Δ Θ A} (s : T.Sub Ξ Δ) (u : T.Sub Ξ Θ) (t : T.Term Ξ A)
      (ρ : I.Env X.Live Δ) (τ : I.Env Y.Live Θ) → Substitutions.RelatedEntries s u ρ τ
      → R.Related A (X.Direct.eval (T.substT s t) ρ) (Y.Direct.eval (T.substT u t) τ)
    substituted {A = A} s u t ρ τ h = transport
      (λ i → R.Related A (X.Direct.eval-subst s t ρ (~ i)) (Y.Direct.eval-subst u t τ (~ i)))
      (fundamental t (X.Direct.subEnv s ρ) (Y.Direct.subEnv u τ) (entries s u ρ τ h))

    module Closed {Ξ Γ x a} (s u : T.Sub Ξ L.ε) (t : T.Term Ξ (H.Pg Γ x a))
      (γ : X.M.Env Γ) (δ : Y.M.Env Γ) (e : K.envR Γ γ δ) where
      module Left = X.Closed (T.substT s t) γ
      module Right = Y.Closed (T.substT u t) δ
      module Trace = C.T a {γ} {δ} e

      -- Two separately closed terms generate their own machine instructions.
      -- The receipt relation quantifies over all replies at their actual cuts.
      executed : Substitutions.RelatedEntries s u tt* tt* →
        Trace.ProgramR (K.KeyVal x γ δ e) Left.executed Right.executed
      executed h = transport
        (λ i → Trace.ProgramR (K.KeyVal x γ δ e) (Left.whole-tree (~ i)) (Right.whole-tree (~ i)))
        (substituted s u t tt* tt* h γ δ e)
