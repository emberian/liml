{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionLambdaCertificates where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEq; invEquiv; secEq; retEq)
open import Cubical.Foundations.Path using (compPathlEquiv; compPathrEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
import ConversionLambda
import ConversionLambdaNormal
import ConversionLambdaEquations
import ConversionLambdaSoundness
import ConversionLambdaStability

module For {ℓ} (Base : Type ℓ) (Constant : ConversionLambda.Over.Sort Base → Type ℓ) where
  open ConversionLambdaNormal.For Base Constant
  open ConversionLambdaEquations.For Base Constant using (nf-invariant; path-equation)
  open ConversionLambdaSoundness.For Base Constant using (normalizes)
  open ConversionLambdaStability.For Base Constant using (normal-stable; recover-normal-path)

  private variable
    Γ : Ctx
    A : Sort

  -- Interpret the composition and reversal in the supplied certificate
  -- directly as composition and reversal of paths between its readbacks.
  itinerary : {t u : Term Γ A} → t ≈ u → nf t ≡ nf u
  itinerary eq-refl = refl
  itinerary (eq-sym e) = sym (itinerary e)
  itinerary (eq-trans e d) = itinerary e ∙ itinerary d
  itinerary (eq-lam e) = nf-invariant (eq-lam e)
  itinerary (eq-app e d) = nf-invariant (eq-app e d)
  itinerary (eq-beta b x) = nf-invariant (eq-beta b x)
  itinerary (eq-eta f) = nf-invariant (eq-eta f)

  itinerary-path : {t u : Term Γ A} (p : t ≡ u) →
                   itinerary (path-equation p) ≡ cong nf p
  itinerary-path {t = t} = J (λ u p → itinerary (path-equation p) ≡ cong nf p)
    (cong (itinerary {t = t} {u = t}) (substRefl {B = t ≈_} eq-refl))

  -- An open program can request a particular path (with nontrivial
  -- holonomy) between two normalized terms. Its equational receipt
  -- reproduces that path with all endpoint adjustments accounted for.
  module Between (t u : Term Γ A) where
    private
      m = nf t
      n = nf u
      left = normalizes t
      right = normalizes u
      adjust : (nf (embed m) ≡ nf (embed n)) ≃ (m ≡ n)
      adjust = pathToEquiv (λ i → normal-stable m i ≡ normal-stable n i)

      embed-path : (p : m ≡ n) → cong nf (cong embed p) ≡ invEq adjust p
      embed-path p = sym (retEq adjust (cong nf (cong embed p))) ∙
        cong (invEq adjust) (recover-normal-path p)

      attach : (m ≡ n) ≃ (m ≡ n)
      attach = invEquiv adjust ∙ₑ compPathrEquiv (sym (itinerary right)) ∙ₑ compPathlEquiv (itinerary left)

      splice : m ≡ n → t ≈ u
      splice p = eq-trans left (eq-trans (path-equation (cong embed p)) (eq-sym right))

      splice-path : (p : m ≡ n) → itinerary (splice p) ≡ attach .fst p
      splice-path p = cong (λ h → itinerary left ∙ h ∙ sym (itinerary right))
                           (itinerary-path (cong embed p) ∙ embed-path p)

    record-path : m ≡ n → t ≈ u
    record-path wanted = splice (invEq attach wanted)

    replay-path : (wanted : m ≡ n) → itinerary (record-path wanted) ≡ wanted
    replay-path wanted = splice-path (invEq attach wanted) ∙ secEq attach wanted

    -- The same construction carries dependent evidence in any family,
    -- without set or proposition restrictions on the evidence.
    replay-evidence : ∀ {v} (P : Nf Γ A → Type v) (wanted : m ≡ n) (z : P m) →
      subst P (itinerary (record-path wanted)) z ≡ subst P wanted z
    replay-evidence P wanted z = cong (λ p → subst P p z) (replay-path wanted)
