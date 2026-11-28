{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativePaidAlignment where

open import Cubical.Foundations.Prelude
import PureLambdaNormal as L
import PureLambdaDirected as P
import GenerativeTelescope as G
import GenerativeTelescopeActions as C
import GenerativeReadback as R
import GenerativeRelatedEnvironments
import GenerativeReceiptPasting
import GenerativeNormalWarrants
import GenerativeConversionCoherence

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module E = GenerativeReceiptPasting.Model K T Answers
  module W = E.W
  module B = E.B
  module D = E.D
  module S = GenerativeRelatedEnvironments.Model K T Answers
  module N = GenerativeNormalWarrants.Model K T Answers
  module Q = GenerativeConversionCoherence.Model K T Answers

  Comparison : Type ℓ
  Comparison = ∀ {Γ a} {s u : G.Tel Γ} {A B′ : G.Ty Γ a} {t v : L.Term Γ a}
    (V : G.Valid s) (X : G.Valid u) (q : A G.≅ B′) (e : t L.≈ v)
    (h : G.Has s A t) (k : G.Has u B′ v)
    (ρ : D.Env Γ) (η : W.WEnv s ρ) (ξ : W.WEnv u ρ) → S.Slots s u ρ η ξ →
    PathP (λ i → B.convert-family q ρ (D.sound e ρ i) i) (W.evalW h ρ η) (W.evalW k ρ ξ)

  Readback : Type ℓ
  Readback = ∀ {Γ a} {s : G.Tel Γ} {A : G.Ty Γ a} {t : L.Term Γ a}
    (V : G.Valid s) (h : G.Has s A t) (ρ : D.Env Γ) (η : W.WEnv s ρ) →
    PathP (λ i → B.El A ρ (D.sound (P.equation (P.normalize t)) ρ i))
      (W.evalW h ρ η) (W.evalW (R.readback V h) ρ η)

  from-readback : Readback → Comparison
  from-readback normalizes {s = s} {u} {t = t} {v} V X q e h k ρ η ξ paid =
    E.At.paste {s = s} {u = u} q ρ η ξ e h k (R.readback V h) (R.readback X k)
      (normalizes V h ρ η) (normalizes X k ρ ξ)
      (λ n → N.normal n (N.runs s u ρ η ξ paid) q)

  fixed : Comparison → ∀ {Γ a} {s : G.Tel Γ} {A : G.Ty Γ a} {t : L.Term Γ a}
    (V : G.Valid s) (h k : G.Has s A t) (ρ : D.Env Γ) (η : W.WEnv s ρ) →
    W.evalW h ρ η ≡ W.evalW k ρ η
  fixed compare {s = s} {A} {t} V h k ρ η =
    subst (λ p → PathP (λ i → p i) (W.evalW h ρ η) (W.evalW k ρ η)) (Q.unit A ρ (D.eval t ρ))
      (compare V V (C.eq-refl A) L.eq-refl h k ρ η η (S.same-slots s ρ η))
