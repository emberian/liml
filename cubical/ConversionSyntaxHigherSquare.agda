{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherSquare where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Unit.Base using (tt*)
import ConversionLambdaInterpretationCoherence
import ConversionLambdaNormal
import ConversionLambdaSoundness
import ConversionSyntaxHigherAdequacy as Adequacy

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  private
    module Ground = Adequacy.Over.P.O Atom Edge using (Ground)
    module H = Adequacy.Over.H Atom Edge using (Base; Op; Stage; synth; Pr; Pg; stage-invariant)
    module Staging = Adequacy.Over.H.Staging Atom Edge using (eval; invariant)
    module L = Adequacy.Over.L Atom Edge using (ε)
    module T = Adequacy.Over.T Atom Edge using (Term; _≈_)
    module I = Adequacy.Over.I Atom Edge using (Env)
    module N = ConversionLambdaNormal.For H.Base H.Op using (embed; nf)
    module Sound = ConversionLambdaSoundness.For H.Base H.Op using (normalizes)

  module At {m} (G : Ground.Ground m) where
    private
      module K = Adequacy.Over.At Atom Edge G using (Live; meaning; Accurately; primitives; adequate)
      module M = Adequacy.Over.At.M Atom Edge G using (Env; val)
      module B = Adequacy.Over.At.B Atom Edge G using (compile-plan)
      module E = Adequacy.Over.At.E Atom Edge G using (perform; compile-exact)
      module VM = Adequacy.Over.At.VM Atom Edge G using (run; adequate)
      module R = Adequacy.Over.At.R Atom Edge G using (RelatedEnv)
      module Direct = Adequacy.Over.At.Direct Atom Edge G using (eval; invariant)
      module C = ConversionLambdaInterpretationCoherence.For.Models H.Base H.Op
        H.Stage K.Live K.Accurately H.synth K.meaning K.primitives using (coherent)

    -- At a proof sort the staging edge is evaluated as a lexical proof.
    -- At a script sort it executes a plan in the recipient's environment.
    proof-square : ∀ {Ξ Γ a} {t u : T.Term Ξ (H.Pr Γ a)} (d : t T.≈ u)
      (ρ : I.Env H.Stage Ξ) (σ : I.Env K.Live Ξ) (e : R.RelatedEnv Ξ ρ σ) (γ : M.Env Γ) →
      PathP (λ i → M.val (Staging.invariant d ρ i) γ ≡ Direct.invariant d σ i γ)
        (K.adequate t ρ σ e γ) (K.adequate u ρ σ e γ)
    proof-square d ρ σ e γ i = C.coherent d ρ σ e i γ

    script-square : ∀ {Ξ Γ x a} {t u : T.Term Ξ (H.Pg Γ x a)} (d : t T.≈ u)
      (ρ : I.Env H.Stage Ξ) (σ : I.Env K.Live Ξ) (e : R.RelatedEnv Ξ ρ σ) (γ : M.Env Γ) →
      PathP (λ i → E.perform (Staging.invariant d ρ i) γ ≡ Direct.invariant d σ i γ)
        (K.adequate t ρ σ e γ) (K.adequate u ρ σ e γ)
    script-square d ρ σ e γ i = C.coherent d ρ σ e i γ

    execution-agrees : ∀ {Ξ Γ x a} (t : T.Term Ξ (H.Pg Γ x a))
      (ρ : I.Env H.Stage Ξ) (σ : I.Env K.Live Ξ) (e : R.RelatedEnv Ξ ρ σ) (γ : M.Env Γ) →
      VM.run (B.compile-plan (Staging.eval t ρ)) γ ≡ Direct.eval t σ γ
    execution-agrees t ρ σ e γ =
      VM.adequate (B.compile-plan p) γ ∙ E.compile-exact p γ ∙ K.adequate t ρ σ e γ
      where p = Staging.eval t ρ

    -- As the certificate varies the plan, both compiler correctness
    -- paths vary with it. Pasting at each point retains the specific
    -- VM-to-live witnesses at both ends.
    execution-square : ∀ {Ξ Γ x a} {t u : T.Term Ξ (H.Pg Γ x a)} (d : t T.≈ u)
      (ρ : I.Env H.Stage Ξ) (σ : I.Env K.Live Ξ) (e : R.RelatedEnv Ξ ρ σ) (γ : M.Env Γ) →
      PathP (λ i → VM.run (B.compile-plan (Staging.invariant d ρ i)) γ ≡ Direct.invariant d σ i γ)
        (execution-agrees t ρ σ e γ) (execution-agrees u ρ σ e γ)
    execution-square d ρ σ e γ i =
      VM.adequate (B.compile-plan p) γ ∙ E.compile-exact p γ ∙ script-square d ρ σ e γ i
      where p = Staging.invariant d ρ i

    closed-execution-square : ∀ {Γ x a} {t u : T.Term L.ε (H.Pg Γ x a)} (d : t T.≈ u) (γ : M.Env Γ) →
      PathP (λ i → VM.run (B.compile-plan (H.stage-invariant d i)) γ ≡ Direct.invariant d tt* i γ)
        (Adequacy.Over.At.Closed.whole-tree Atom Edge G t γ) (Adequacy.Over.At.Closed.whole-tree Atom Edge G u γ)
    closed-execution-square {t = t} {u = u} d γ =
      subst2 (PathP (λ i → VM.run (B.compile-plan (H.stage-invariant d i)) γ ≡ Direct.invariant d tt* i γ))
        (sym (Adequacy.Over.At.Closed.whole-tree-computes Atom Edge G t γ)) (sym (Adequacy.Over.At.Closed.whole-tree-computes Atom Edge G u γ))
        (execution-square d tt* tt* tt* γ)

    module NormalizeProof {Γ a} (t : T.Term L.ε (H.Pr Γ a)) (γ : M.Env Γ) where
      normal = N.embed (N.nf t)
      certificate = Sound.normalizes t
      square : PathP (λ i → M.val (Staging.invariant certificate tt* i) γ ≡ Direct.invariant certificate tt* i γ)
        (K.adequate t tt* tt* tt* γ) (K.adequate normal tt* tt* tt* γ)
      square = proof-square certificate tt* tt* tt* γ

    module NormalizeScript {Γ x a} (t : T.Term L.ε (H.Pg Γ x a)) (γ : M.Env Γ) where
      normal = N.embed (N.nf t)
      certificate = Sound.normalizes t
      square : PathP (λ i → VM.run (B.compile-plan (H.stage-invariant certificate i)) γ
                            ≡ Direct.invariant certificate tt* i γ)
        (Adequacy.Over.At.Closed.whole-tree Atom Edge G t γ) (Adequacy.Over.At.Closed.whole-tree Atom Edge G normal γ)
      square = closed-execution-square certificate γ
