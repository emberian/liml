{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionLambdaInterpretationCoherence where

open import Cubical.Foundations.Prelude hiding (Sub)
import ConversionLambda
import ConversionLambdaInterpretation
import ConversionLambdaInterpretationRenaming
import ConversionLambdaInterpretationSubstitution
import RelationPathOps

module For {ℓ} (Base : Type ℓ) (Constant : ConversionLambda.Over.Sort Base → Type ℓ) where
  open ConversionLambda.Over Base
  open Language Constant
  module I = ConversionLambdaInterpretation.For Base Constant

  module Models {m n q} (F : Base → Type m) (G : Base → Type n)
    (R : (b : Base) → F b → G b → Type q)
    (k : ∀ {A} → Constant A → I.Val F A)
    (h : ∀ {A} → Constant A → I.Val G A)
    (kR : ∀ {A} (c : Constant A) → I.Relation.Related F G R A (k c) (h c)) where
    private
      module M = I.Model F k
      module N = I.Model G h
      module Rel = I.Relation F G R
      module Renaming = ConversionLambdaInterpretationRenaming.For.Models Base Constant F G R k h kR
      module Substitution = ConversionLambdaInterpretationSubstitution.For.Models Base Constant F G R k h kR

      fund : ∀ {Γ A} (t : Term Γ A) (ρ : I.Env F Γ) (σ : I.Env G Γ) →
        Rel.RelatedEnv Γ ρ σ → Rel.Related A (M.eval t ρ) (N.eval t σ)
      fund = Rel.fundamental k h kR

    -- A certificate supplies its own path in each model. Transport
    -- along those paths carries the witness generated for the source
    -- term to the witness generated for the target term.
    coherent : ∀ {Γ A} {t u : Term Γ A} (d : t ≈ u)
      (ρ : I.Env F Γ) (σ : I.Env G Γ) (r : Rel.RelatedEnv Γ ρ σ) →
      PathP (λ i → Rel.Related A (M.invariant d ρ i) (N.invariant d σ i)) (fund t ρ σ r) (fund u ρ σ r)
    coherent eq-refl ρ σ r = refl
    coherent (eq-sym d) ρ σ r i = coherent d ρ σ r (~ i)
    coherent {A = A} (eq-trans d e) ρ σ r =
      RelationPathOps.compose (Rel.Related A) (M.invariant d ρ) (M.invariant e ρ)
        (N.invariant d σ) (N.invariant e σ) (coherent d ρ σ r) (coherent e ρ σ r)
    coherent (eq-lam d) ρ σ r i x y s = coherent d (ρ , x) (σ , y) (r , s) i
    coherent (eq-app d e) ρ σ r i =
      coherent d ρ σ r i (M.invariant e ρ i) (N.invariant e σ i) (coherent e ρ σ r i)
    coherent (eq-beta b a) ρ σ r = Substitution.beta-related b a ρ σ r
    coherent (eq-eta {A} f) ρ σ r i x y s = Renaming.weaken-related {A = A} f ρ σ r x y s (~ i) x y s
