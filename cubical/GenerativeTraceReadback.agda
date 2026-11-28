{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeTraceReadback where

open import Cubical.Foundations.Prelude
import PureLambdaNormal as L
import PureLambdaDenotation
import PureLambdaFullCoherence
import PureLambdaDirected as P
import PureLambdaEquations as Eq
import PureLambdaSoundness as Norm
import AuthoredNormalizationPath
import GenerativeAnnotation as N
import GenerativeKeyTrace as Trace

module Model {ℓ} (K Ticket : Type ℓ) where
  module D = PureLambdaDenotation.Model K Ticket
  private module Coherent = PureLambdaFullCoherence.Model K Ticket
  private module Law = AuthoredNormalizationPath.Model K Ticket

  module Complete {Γ} (start : L.Term Γ L.key) (ρ : D.Env Γ) {ss} {x y : N.ExprCode Γ L.key}
    (at-head : start ≡ N.term x) (t : Trace.Steps ss x y) where
    private
      cast : ∀ {a} {v u : L.Term Γ a} → v ≡ u → v L.≈ u
      cast {v = v} p = subst (v L.≈_) p L.eq-refl
      prefix = L.eq-trans (cast at-head) (P.equation (Trace.directed t))
      -- Normalize the residual and use invariance to identify its normal
      -- form with the saved source’s. The original prefix is retained.
      finish = L.eq-trans (Norm.normalizes (N.term y)) (cast (cong L.embed (sym (Eq.nf-invariant prefix))))
      written = L.eq-trans prefix finish
    route = D.sound written ρ

    joins : route ≡ Law.route start ρ
    joins = Coherent.all-derivations written (Norm.normalizes start) ρ ∙ Law.agrees start ρ

    readback : ∀ {v} (F : K → Type v) (old : F (route i0)) (new : F (route i1)) →
      subst F (Law.route start ρ) old ≡ new → PathP (λ i → F (route i)) old new
    readback F old new e = toPathP (cong (λ p → subst F p old) joins ∙ e)
