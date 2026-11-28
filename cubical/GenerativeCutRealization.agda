{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeCutRealization where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEq; equivΠCod; fiber)
open import Cubical.Foundations.HLevels using (isContrΣ; isContr→isContrPath)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; Σ-cong-equiv-snd)
open import Cubical.Data.Unit using (Unit*; isContrUnit*; isContr→≃Unit*)
import GenerativeTelescope as G
import GenerativeEmbedding
import ExternalCutRealization
import PureLambdaSyntax as L

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module B = GenerativeEmbedding.Model K T Answers
  module I = B.I
  module D = I.D
  module X = ExternalCutRealization.Model K T

  -- The observed raw prefix supplies all of the binder's value inputs.
  -- The loader must supply each binder's evidence at those actual inputs.
  Due : ∀ {Γ} → G.Tel Γ → D.Env Γ → Type ℓ
  Due G.root δ = Unit*
  Due (G.snoc s A) δ = Due s (X.tail δ) × B.El A (X.tail δ) (δ L.vz)

  private
    empty-env : isContr (D.Env L.∅)
    empty-env .fst ()
    empty-env .snd δ i ()

  pay : ∀ {Γ} (s : G.Tel Γ) (δ : D.Env Γ) →
    fiber {B = D.Env Γ} (I.env (B.worlds s)) δ ≃ Due s δ
  pay G.root δ = isContr→≃Unit* (isContrΣ isContrUnit* (λ _ → isContr→isContrPath empty-env _ δ))
  pay (G.snoc s A) δ = X.extend-realizers (B.worlds s) (B.family (B.worlds s) A) δ
    ∙ₑ Σ-cong-equiv-snd (λ prefix → pathToEquiv (λ i → B.El A (snd prefix i) (δ L.vz)))
    ∙ₑ Σ-cong-equiv-fst {B = λ _ → B.El A (X.tail δ) (δ L.vz)} (pay s (X.tail δ))

  -- The left side includes the world map, its tracks and the proof
  -- that its written code is σ. Distinct pinned world maps can have
  -- distinct tracks even when their underlying written programs coincide.
  exact : ∀ {Γ Δ} (s : G.Tel Γ) (Ω : I.Context Δ) (σ : L.Sub Γ Δ) →
    X.Tracked (B.worlds s) Ω σ ≃ ((ω : I.World Ω) → Due s (D.subEnv σ (I.env Ω ω)))
  exact s Ω σ = X.realizations (B.worlds s) Ω σ ∙ₑ equivΠCod (λ ω → pay s (D.subEnv σ (I.env Ω ω)))

  instantiate : ∀ {Γ Δ} (s : G.Tel Γ) (Ω : I.Context Δ) (σ : L.Sub Γ Δ) →
    ((ω : I.World Ω) → Due s (D.subEnv σ (I.env Ω ω))) → I.Map (B.worlds s) Ω
  instantiate s Ω σ supplied = X.realize {U = B.worlds s} {Ω = Ω} {σ = σ}
    (λ ω → invEq (pay s (D.subEnv σ (I.env Ω ω))) (supplied ω))

  written : ∀ {Γ Δ} (s : G.Tel Γ) (Ω : I.Context Δ) (σ : L.Sub Γ Δ)
    (supplied : (ω : I.World Ω) → Due s (D.subEnv σ (I.env Ω ω))) →
    Path (L.Sub Γ Δ) (I.syntax-map (instantiate s Ω σ supplied)) σ
  written s Ω σ supplied = refl
