{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeEnvironmentMap where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaSyntax as L
import GenerativeTelescope as S
import GenerativeTelescopeSubstitution as Z
import GenerativeWarrants
import GenerativeEnvironmentStore

-- A fitted source map can run on a live environment immediately. Each
-- input variable's reconstructed receipt is carried to the family at its
-- actual value. Laws for successive executions are proved separately.
module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private
    module W = GenerativeWarrants.Model K T Answers
    module B = W.B
    module D = B.D
    module I = B.I
    open GenerativeEnvironmentStore.Model K T Answers using (store)

  write : ∀ {Γ Δ} {s : S.Tel Γ} {u : S.Tel Δ} (σ : L.Sub Γ Δ) (fit : Z.SubFit s u σ)
    (δ : D.Env Δ) → W.WEnv u δ → W.WEnv s (D.subEnv σ δ)
  write {s = s} σ fit δ η v = transport
    (B.sub-family σ (S.lookup s v) δ (D.subEnv σ δ) (λ _ → refl) (D.eval (σ v) δ))
    (W.evalW (fit v) δ η)

  execute : ∀ {Γ Δ} {s : S.Tel Γ} {u : S.Tel Δ} (σ : L.Sub Γ Δ) →
    Z.SubFit s u σ → I.Map (store s) (store u)
  execute {s = s} {u} σ fit = I.map σ
    (λ { (δ , η) → D.subEnv σ δ , write {s = s} {u} σ fit δ η }) (λ _ → refl)
