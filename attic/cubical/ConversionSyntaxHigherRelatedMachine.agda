{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherRelatedMachine where

open import Cubical.Foundations.Prelude hiding (Sub)
import ConversionSyntaxHigherRelation
import ConversionSyntaxHigherRelatedPlan

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  open ConversionSyntaxHigherRelation.Over Atom Edge using (module H; module I; module O)

  module For {m} (G G′ : O.Ground m) (rel : O.GroundRel G G′ m) where
    open ConversionSyntaxHigherRelation.Over.For Atom Edge G G′ rel
    module Plan = ConversionSyntaxHigherRelatedPlan.Over.For Atom Edge G G′ rel
      using (compile-related; module Bld; module VM₀; module VM₁)

    module Lower {Ξ Γ x a} (t : H.T.Term Ξ (H.Pg Γ x a))
      (ξ ζ : I.Env H.Stage Ξ) (ρ : I.Env X.Live Ξ) (τ : I.Env Y.Live Ξ)
      (left : X.R.RelatedEnv Ξ ξ ρ) (right : Y.R.RelatedEnv Ξ ζ τ)
      (across : R.RelatedEnv Ξ ρ τ)
      (γ : X.M.Env Γ) (δ : Y.M.Env Γ) (e : K.envR Γ γ δ) where
      module Trace = C.T a {γ} {δ} e
      private
        p = H.Staging.eval t ξ
        q = H.Staging.eval t ζ
      first = Plan.Bld.compile-plan p
      second = Plan.Bld.compile-plan q

      -- The two compilation environments may stage different function
      -- bodies. Each compiled tree is compared at its own receiving cut.
      abstract
        executed : Trace.ProgramR (K.KeyVal x γ δ e)
          (Plan.VM₀.run first γ) (Plan.VM₁.run second δ)
        executed = Plan.compile-related p q {γ} {δ} e
          (transport (λ i → Trace.ProgramR (K.KeyVal x γ δ e)
            (X.adequate t ξ ρ left γ (~ i)) (Y.adequate t ζ τ right δ (~ i)))
            (fundamental t ρ τ across γ δ e))
