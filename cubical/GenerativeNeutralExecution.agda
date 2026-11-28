{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeNeutralExecution where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as S
import GenerativeNeutralMapSlots
import GenerativeExecutionComposition
import GenerativeEnvironmentExecution
import DependentInterface

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module R = GenerativeExecutionComposition.Model K T Answers using (module Chain; module Identity)
  private module N = GenerativeNeutralMapSlots.Model K T Answers using (module At)
  private module E = GenerativeEnvironmentExecution.Model K T Answers using (executable)
  private module I = DependentInterface.Model K T using (identity; compose)

  module Identity {Γ} (s : G.Tel Γ) (word : ∀ {a} → L.Var Γ a → L.Ne Γ a) where
    open N.At s s word using (program; receipts)
    abstract
      unit : (fit : S.SubFit s s program) → Path (L.Sub Γ Γ) program L.idS →
        E.executable {s = s} {s} program fit ≡ I.identity
      unit fit = R.Identity.unit s program fit (receipts fit)

  module Chain {Γ Δ Θ} (s : G.Tel Γ) (u : G.Tel Δ) (z : G.Tel Θ)
    (σ : L.Sub Γ Δ) (τ : L.Sub Δ Θ) (word : ∀ {a} → L.Var Γ a → L.Ne Θ a) where
    open N.At s z word using (program; receipts)
    abstract
      fusion : (f : S.SubFit s u σ) (g : S.SubFit u z τ) (h : S.SubFit s z program) →
        Path (L.Sub Γ Θ) program (λ v → L.substT τ (σ v)) →
        E.executable {s = s} {z} program h ≡ I.compose (E.executable {s = s} {u} σ f) (E.executable {s = u} {z} τ g)
      fusion f g h = R.Chain.chain s u z σ τ program f g h (receipts h)
