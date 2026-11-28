{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeStructuralTracks where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.HLevels using (isSet→SquareP)
import PureLambdaSyntax as L
import GenerativeTelescope as S
import GenerativeTelescopeActions as C
import GenerativeFamilyChart
import GenerativeConversionCoherence

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module F = GenerativeFamilyChart.Model K T Answers
  module B = F.B
  module D = F.D
  module G = F.G
  module H = F.H

  -- When a slot arrives along an external path, its target tag travels
  -- from the supplied source. Only the compared routes in that chart are
  -- unique. The external path can have arbitrary monodromy.
  module Along {w Γ} {ρ γ : D.Env Γ} (η : G.Env⁺ w ρ) (q : B.EnvLine ρ γ) where
    target : G.Env⁺ w γ
    target {a} v = subst (G.P w a) (q v) (η v)

    track : F.Track η target q
    track {a} v = subst-filler (G.P w a) (q v) (η v)

  module Ren {Γ Δ} (r : L.Ren Γ Δ) (δ : D.Env Δ) (γ : D.Env Γ) (q : B.EnvLine (D.renEnv r δ) γ) where
    δ⁺ = H.context δ
    open Along (λ v → δ⁺ (r v)) q public renaming (target to γ⁺)

    conv-square : ∀ {a} {A A′ : S.Ty Γ a} (e : A S.≅ A′) (v : D.Val a) →
      Square (B.convert-family (C.ren-eq r e) δ v) (B.convert-family e γ v)
        (B.ren-family r A δ γ q v) (B.ren-family r A′ δ γ q v)
    conv-square {a} {A} {A′} e v i j = fst (square i j) v
      where
      square = isSet→SquareP (λ _ _ → F.graphSet (Δ , δ) a)
        (λ j → (λ x → B.convert-family (C.ren-eq r e) δ x j) , F.conv (C.ren-eq r e) δ⁺ j)
        (λ j → (λ x → B.convert-family e γ x j) , F.conv e γ⁺ j)
        (λ i → (λ x → B.ren-family r A δ γ q x i) , F.ren r A δ⁺ γ⁺ q track i)
        (λ i → (λ x → B.ren-family r A′ δ γ q x i) , F.ren r A′ δ⁺ γ⁺ q track i)

  module Sub {Γ Δ} (σ : L.Sub Γ Δ) (δ : D.Env Δ) (γ : D.Env Γ) (q : B.EnvLine (D.subEnv σ δ) γ) where
    δ⁺ = H.context δ
    open Along (λ v → G.eval⁺ (σ v) δ⁺) q public renaming (target to γ⁺)

    conv-square : ∀ {a} {A A′ : S.Ty Γ a} (e : A S.≅ A′) (v : D.Val a) →
      Square (B.convert-family (C.sub-eq σ e) δ v) (B.convert-family e γ v)
        (B.sub-family σ A δ γ q v) (B.sub-family σ A′ δ γ q v)
    conv-square e v = GenerativeConversionCoherence.Model.sub-square K T Answers σ e δ γ q v
