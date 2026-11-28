{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeReflectedMapComposition where

open import Cubical.Foundations.Prelude
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as S
import GenerativeGroundSelectors as Q
import GenerativeGroundOwnership as O
import GenerativeGroundMap as Map
import GenerativeReflectedEnvironment as Rep
import GenerativeReflectedMaps as Maps

module For {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  open Rep.For Atom Edge using (Fields; module R)
  open Maps.For Atom Edge using (relabel; regraft; composite)
  private variable
    Γ Δ Θ : L.Ctx
    α β χ : O.Layout Γ
    Ω : R.Con

  private
    composed-action : (f : Map.Map α β) (b : Map.Map β χ) (c : Map.Map α χ) → c ≡ Map.then f b →
      (e : Fields χ Ω) → relabel c e ≡ relabel f (relabel b e)
    composed-action f b c p e = cong (λ m → relabel m e) p ∙ composite f b e

  sequence : (g : Q.Ground Γ) (h : Q.Ground Δ) (j : Q.Ground Θ) (T : G.Tel Γ) (U : G.Tel Δ) (Z : G.Tel Θ)
    (W : G.Valid U) (V : G.Valid Z) (σ : L.Sub Γ Δ) (τ : L.Sub Δ Θ) (c : S.SubFit T U σ) (d : S.SubFit U Z τ)
    (e : Fields (O.lower-layout j Z) Ω) →
    regraft g j T Z V (λ v → L.substT τ (σ v)) (S.compose {T = T} {U = U} {Z = Z} {σ = σ} {τ = τ} c d) e ≡ regraft g h T U W σ c (regraft h j U Z V τ d e)
  sequence {Ω = Ω} g h j T U Z W V σ τ c d e = composed-action
    {α = O.lower-layout g T} {β = O.lower-layout h U} {χ = O.lower-layout j Z} {Ω = Ω}
    (Map.realize g h T U W σ c) (Map.realize h j U Z V τ d)
    (Map.realize g j T Z V (λ v → L.substT τ (σ v)) (S.compose {T = T} {U = U} {Z = Z} {σ = σ} {τ = τ} c d))
    (Map.realize-then g h j T U Z W V σ τ c d) e
