{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeExecutionAgreement where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as S
import GenerativeMapCongruence
import GenerativePaidConversion
import GenerativeEnvironmentStore
import GenerativeEnvironmentExecution
import SemanticCutAction

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module P = GenerativeMapCongruence.Model K T Answers using (module At)
  private module W = GenerativePaidConversion.Model K T Answers using (fixed)
  private module Run = GenerativeEnvironmentExecution.Model K T Answers using (executable)
  private module Store = GenerativeEnvironmentStore.Model K T Answers using (presentation)
  private module A = SemanticCutAction.Model K T using (move)

  -- Different successful typings of the two end programs can each
  -- supply their own proofs. Comparing the resulting public world maps
  -- keeps the path components of their cuts as well as their values.
  abstract
    along : ∀ {Γ Δ} (s : G.Tel Γ) (u : G.Tel Δ) (v : G.Valid u)
      (σ τ : L.Sub Γ Δ) (p : Path (L.Sub Γ Δ) σ τ) (f : S.SubFit s u σ) (g : S.SubFit s u τ) →
      Run.executable {s = s} {u} σ f ≡ Run.executable {s = s} {u} τ g
    along s u v σ τ p f g = cong (fst (A.move (sym (Store.presentation s)) (sym (Store.presentation u))))
      (P.At.Run.along W.fixed s u v σ f τ p g)
