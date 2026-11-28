{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeExecutionComposition where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as S
import GenerativeExecutionAgreement
import GenerativeEnvironmentExecution
import DependentInterface

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module P = GenerativeExecutionAgreement.Model K T Answers using (along)
  private module Run = GenerativeEnvironmentExecution.Model K T Answers using (executable; unit; module Chain)
  private module I = DependentInterface.Model K T using (identity; compose)

  module Chain {Γ Δ Θ} (s : G.Tel Γ) (u : G.Tel Δ) (z : G.Tel Θ) (V : G.Valid z)
    (σ : L.Sub Γ Δ) (τ : L.Sub Δ Θ) (κ : L.Sub Γ Θ)
    (f : S.SubFit s u σ) (g : S.SubFit u z τ) (h : S.SubFit s z κ) where
    private
      στ : L.Sub Γ Θ
      στ v = L.substT τ (σ v)
      fitted : S.SubFit s z στ
      fitted = S.compose {T = s} {u} {z} {σ} {τ} f g
      compiled = Run.executable {s = s} {z} στ fitted
      direct = Run.executable {s = s} {z} κ h
      first = Run.executable {s = s} {u} σ f
      second = Run.executable {s = u} {z} τ g
      module Machine = Run.Chain s u z σ τ f g using (runs-together)

    abstract
      -- The receiver can derive the fused program's map on its own.
      chain : Path (L.Sub Γ Θ) κ στ → direct ≡ I.compose first second
      chain p = edge ∙ Machine.runs-together
        where
        edge : direct ≡ compiled
        edge = P.along s z V κ στ p h fitted

  module Identity {Γ} (s : G.Tel Γ) (V : G.Valid s)
    (σ : L.Sub Γ Γ) (f : S.SubFit s s σ) where
    abstract
      unit : Path (L.Sub Γ Γ) σ L.idS → Run.executable {s = s} {s} σ f ≡ I.identity
      unit p = P.along s s V σ L.idS p f (S.identity {T = s}) ∙ Run.unit s
