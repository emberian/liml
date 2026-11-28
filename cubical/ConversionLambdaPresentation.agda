{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionLambdaPresentation where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.HLevels using (isPropΠ3; isOfHLevelPathP')
open import Cubical.Data.Sigma.Properties using (Σ≡Prop)
import Cubical.HITs.SetQuotients as Q
import Cubical.HITs.SetTruncation as T
import ConversionLambda
import ConversionLambdaNormal
import ConversionLambdaSoundness
import ConversionLambdaEquations
import ConversionLambdaStability
import ConversionLambdaStructure
import ConversionLambdaSubstitutions

module For {ℓ} (Base : Type ℓ) (Constant : ConversionLambda.Over.Sort Base → Type ℓ) where
  open ConversionLambdaNormal.For Base Constant
  open ConversionLambdaSoundness.For Base Constant using (normalizes)
  open ConversionLambdaEquations.For Base Constant using (nf-invariant)
  open ConversionLambdaStability.For Base Constant using (normal-stable)
  open ConversionLambdaStructure.For Base Constant using (rename-eq; subst-eq)
  open ConversionLambdaSubstitutions.For Base Constant using (normalize-rename; readSub; act; normalize-substitute)

  private
    variable
      Γ Δ : Ctx
      A : Sort

  -- A set-valued client can identify beta-eta convertible open terms.
  -- Normalization classifies those equivalence classes with no setness
  -- requirement on the original constants or the ground sorts.
  Presented : Ctx → Sort → Type ℓ
  Presented Γ A = Term Γ A Q./ _≈_

  canonical : Presented Γ A → T.∥ Nf Γ A ∥₂
  canonical = Q.rec T.squash₂ (λ t → T.∣ nf t ∣₂)
    (λ t u e → cong T.∣_∣₂ (nf-invariant e))

  representative : T.∥ Nf Γ A ∥₂ → Presented Γ A
  representative = T.rec Q.squash/ (λ n → Q.[ embed n ])

  classification : Presented Γ A ≃ T.∥ Nf Γ A ∥₂
  classification = isoToEquiv (iso canonical representative
    (T.elim (λ n → isProp→isSet (T.squash₂ _ n)) (λ n → cong T.∣_∣₂ (normal-stable n)))
    (Q.elimProp (λ t → Q.squash/ _ t) (λ t → sym (Q.eq/ t _ (normalizes t)))))

  rename-class : Ren Γ Δ → Presented Γ A → Presented Δ A
  rename-class r = Q.rec Q.squash/ (λ t → Q.[ rename r t ]) (λ _ _ e → Q.eq/ _ _ (rename-eq r e))

  subst-class : Sub Γ Δ → Presented Γ A → Presented Δ A
  subst-class σ = Q.rec Q.squash/ (λ t → Q.[ substT σ t ]) (λ _ _ e → Q.eq/ _ _ (subst-eq σ e))

  canonical-rename : (r : Ren Γ Δ) (c : Presented Γ A) →
    canonical (rename-class r c) ≡ T.map (renNf r) (canonical c)
  canonical-rename r = Q.elimProp (λ _ → T.squash₂ _ _) (λ t → cong T.∣_∣₂ (normalize-rename r t))

  canonical-substitute : (σ : Sub Γ Δ) (c : Presented Γ A) →
    T.map (act (readSub σ)) (canonical c) ≡ canonical (subst-class σ c)
  canonical-substitute σ = Q.elimProp (λ _ → T.squash₂ _ _) (λ t → cong T.∣_∣₂ (normalize-substitute σ t))

  -- A set-valued predicate may depend on the canonical class. Its data
  -- on source representatives must follow the path induced by each equation.
  module Elimination {Γ A k} (P : T.∥ Nf Γ A ∥₂ → Type k) (fibers : ∀ n → isSet (P n)) where
    Method = (t : Term Γ A) → P T.∣ nf t ∣₂

    Coherent : Method → Type (ℓ-max ℓ k)
    Coherent m = (t u : Term Γ A) (e : t ≈ u) →
      PathP (λ i → P T.∣ nf-invariant e i ∣₂) (m t) (m u)

    private
      coherent-prop : (m : Method) → isProp (Coherent m)
      coherent-prop m = isPropΠ3 (λ t u e → isOfHLevelPathP' 1 (fibers _) (m t) (m u))

    Methods = Σ Method Coherent

    restrict : ((n : T.∥ Nf Γ A ∥₂) → P n) → Methods
    restrict f = (λ t → f T.∣ nf t ∣₂) , λ t u e i → f T.∣ nf-invariant e i ∣₂

    interpret : Methods → (n : T.∥ Nf Γ A ∥₂) → P n
    interpret (m , coherent) = T.elim fibers
      (λ n → subst P (cong T.∣_∣₂ (normal-stable n)) (m (embed n)))

    computes : (d : Methods) (t : Term Γ A) → interpret d T.∣ nf t ∣₂ ≡ fst d t
    computes (m , coherent) t =
      cong (λ p → subst P p (m (embed (nf t))))
        (T.squash₂ _ _ (cong T.∣_∣₂ (normal-stable (nf t))) (λ i → T.∣ nf-invariant (normalizes t) (~ i) ∣₂))
      ∙ fromPathP (λ i → coherent t (embed (nf t)) (normalizes t) (~ i))

    sections : ((n : T.∥ Nf Γ A ∥₂) → P n) ≃ Methods
    sections = isoToEquiv (iso restrict interpret
      (λ d → Σ≡Prop coherent-prop (funExt (computes d)))
      (λ f → funExt (T.elim (λ n → isProp→isSet (fibers n _ _))
        (λ n → fromPathP (λ i → f T.∣ normal-stable n i ∣₂)))))
