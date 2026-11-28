{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativePaidComparison where

open import Cubical.Foundations.Prelude
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeWarrants
import GenerativeRelatedEnvironments

-- The execution interface can consume a certified comparison without
-- unfolding the normalizer or loading its logical relation.
module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module W = GenerativeWarrants.Model K T Answers
  module B = W.B
  module D = W.D
  module S = GenerativeRelatedEnvironments.Model K T Answers

  Comparison : Type ℓ
  Comparison = ∀ {Γ a} {s u : G.Tel Γ} {A B′ : G.Ty Γ a} {t v : L.Term Γ a}
    (V : G.Valid s) (X : G.Valid u) (q : A G.≅ B′) (e : t L.≈ v)
    (h : G.Has s A t) (k : G.Has u B′ v)
    (ρ : D.Env Γ) (η : W.WEnv s ρ) (ξ : W.WEnv u ρ) → S.Slots s u ρ η ξ →
    PathP (λ i → B.convert-family q ρ (D.sound e ρ i) i) (W.evalW h ρ η) (W.evalW k ρ ξ)
