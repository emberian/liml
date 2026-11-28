{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeExecutionSlots where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as S
import GenerativeMapCongruence
import GenerativeEnvironmentStore
import GenerativeEnvironmentExecution
import SemanticCutAction

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module P = GenerativeMapCongruence.Model K T Answers using (module Compare)
  private module Run = GenerativeEnvironmentExecution.Model K T Answers using (executable)
  private module Store = GenerativeEnvironmentStore.Model K T Answers using (presentation)
  private module A = SemanticCutAction.Model K T using (move)

  module At {Γ Δ} (s : G.Tel Γ) (u : G.Tel Δ) (σ : L.Sub Γ Δ) (f : S.SubFit s u σ) where
    open P.Compare s u σ f public using (Slots)

    abstract
      along : Slots → (τ : L.Sub Γ Δ) (p : Path (L.Sub Γ Δ) σ τ) (g : S.SubFit s u τ) →
        Run.executable {s = s} {u} σ f ≡ Run.executable {s = s} {u} τ g
      along agree τ p g = cong (fst (A.move (sym (Store.presentation s)) (sym (Store.presentation u))))
        (P.Compare.With.along s u σ f agree τ p g)
