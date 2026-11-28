{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeHandoffProjection where

open import Cubical.Foundations.Prelude
import AuthoredNormalizationPath
import PureLambdaFullCoherence
import PureLambdaDenotation
import PureLambdaNormal as L
import PureLambdaSoundness as N

-- These are equalities of conversion paths for all semantic carriers.
-- The external clock used by the vat may still have arbitrary monodromy.
module Model {ℓ} (K Ticket : Type ℓ) where
  private module C = PureLambdaFullCoherence.Model K Ticket using (all-derivations)
  private module D = PureLambdaDenotation.Model K Ticket using (Env; normalization)
  projection : ∀ {Γ b} (f : L.Var Γ L.key) (g : L.Var Γ b) (ρ : D.Env Γ) →
    D.normalization (L.firstT (L.pairT (L.var f) (L.var g))) ρ ≡ refl
  projection f g ρ = C.all-derivations (N.normalizes (L.firstT (L.pairT (L.var f) (L.var g))))
    (L.eq-beta-first (L.var f) (L.var g)) ρ

  private module Law = AuthoredNormalizationPath.Model K Ticket
  abstract
    atomic : ∀ {Γ b} (f : L.Var Γ L.key) (g : L.Var Γ b) (ρ : D.Env Γ) →
      Law.route (L.firstT (L.pairT (L.var f) (L.var g))) ρ ≡ refl
    atomic f g ρ = sym (Law.agrees (L.firstT (L.pairT (L.var f) (L.var g))) ρ) ∙ projection f g ρ
