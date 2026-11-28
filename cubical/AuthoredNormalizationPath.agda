{-# OPTIONS --cubical --safe --guardedness #-}
module AuthoredNormalizationPath where

open import Cubical.Foundations.Prelude
import PureLambdaDenotation
import PureLambdaNormal as L

-- Consumers compare the input programs of this operation before computing
-- the cubical composition produced by the normalization algorithm.
module Model {ℓ} (K Ticket : Type ℓ) where
  private module D = PureLambdaDenotation.Model K Ticket using (eval; Env; normalization)
  abstract
    route : ∀ {Γ a} (t : L.Term Γ a) (ρ : D.Env Γ) → D.eval t ρ ≡ D.eval (L.embed (L.nf t)) ρ
    route t ρ = D.normalization t ρ

    agrees : ∀ {Γ a} (t : L.Term Γ a) (ρ : D.Env Γ) → D.normalization t ρ ≡ route t ρ
    agrees t ρ = refl
