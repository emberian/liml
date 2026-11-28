{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeNeutralMapSlots where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaSyntax as L
import PureLambdaDenotation
import GenerativeTelescope as G
import GenerativeTelescopeActions as Act
import GenerativeTelescopeSubstitution as S
import GenerativeRelatedEnvironments
import GenerativeConversionCoherence
import GenerativeNormalWarrants
import GenerativeWarrants
import GenerativeMapCongruence

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module D = PureLambdaDenotation.Model K T using (Env; eval)
  private module W = GenerativeWarrants.Model K T Answers using (WEnv; evalW)
  private module N = GenerativeNormalWarrants.Model K T Answers using (neutral; runs)
  private module R = GenerativeRelatedEnvironments.Model K T Answers using (same-slots)
  private module C = GenerativeConversionCoherence.Model K T Answers using (unit)
  private module P = GenerativeMapCongruence.Model K T Answers using (module Compare)

  -- At any paid world of the receiving telescope, two derivations of
  -- the same neutral compute equal receipts. No global validity premise
  -- on the receiver or truncation of its higher fibers is used.
  neutral-agrees : ∀ {Γ a} {s : G.Tel Γ} {A : G.Ty Γ a} (n : L.Ne Γ a)
    (h k : G.Has s A (L.embedNe n)) (ρ : D.Env Γ) (η : W.WEnv s ρ) →
    W.evalW h ρ η ≡ W.evalW k ρ η
  neutral-agrees {s = s} {A} n h k ρ η =
    subst (λ p → PathP (λ i → p i) (W.evalW h ρ η) (W.evalW k ρ η))
      (C.unit A ρ (D.eval (L.embedNe n) ρ))
      (N.neutral n (N.runs s s ρ η η (R.same-slots s ρ η)) (Act.eq-refl A) h k)

  module At {Γ Δ} (s : G.Tel Γ) (u : G.Tel Δ) (word : ∀ {a} → L.Var Γ a → L.Ne Δ a) where
    program : L.Sub Γ Δ
    program v = L.embedNe (word v)

    receipts : (f : S.SubFit s u program) → P.Compare.Slots s u program f
    receipts f g v ρ η = neutral-agrees (word v) (f v) (g v) ρ η
