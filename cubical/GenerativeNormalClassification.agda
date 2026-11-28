{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeNormalClassification where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; invEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
import PureLambdaNormal as L
import PureLambdaDirected as P
import PureLambdaSoundness as Sound
import GenerativeTelescope as G
import GenerativeReadback as R
import GenerativeStoreCompleteness
import GenerativeWarrantReadback
import GenerativeWarrantInterpretation
import DependentInterfaceGeneratedConversion

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  open GenerativeWarrantInterpretation.Model K T Answers using (module B; Carries)
  private module Read = GenerativeWarrantReadback.Model K T Answers using (Generators; module Verified)
  private module Store = GenerativeStoreCompleteness.Model K T Answers using (module At)

  module Family {Γ a} {s : G.Tel Γ} (V : G.Valid s) (A : G.Ty Γ a) where
    private module Core = DependentInterfaceGeneratedConversion.Model.At K T (B.worlds s) (B.family (B.worlds s) A) using (over-equivalence; module O)
    module O = Core.O using (Raw; Normal; normalize; Over)
    private
      raw : ∀ {t} → G.Has s A t → O.Raw
      raw {t} h = t , fst (B.authored V h)

    classify-origin : ∀ {t u} (e : t L.≈ u) (h : G.Has s A t) (k : G.Has s A u) →
      Carries e h k ≃ (O.normalize (raw h) ≡ O.normalize (raw k))
    classify-origin e h k = invEquiv (Observed.complete)
      ∙ₑ isoToEquiv (iso (λ w i γ → w γ i) (λ w γ i → w i γ) (λ _ → refl) (λ _ → refl))
      ∙ₑ Core.over-equivalence (raw h) (raw k) e
      where module Observed = Store.At V e h k

    -- This normal form executes the *reconstructed source derivation*.
    -- Its result is a body together with its actual, possibly higher,
    -- authority over the original captured telescope.
    normal : ∀ {t} → G.Has s A t → O.Normal
    normal {t} h = L.nf t , fst (B.authored V (R.readback V h))

    module Checked (laws : Read.Generators) where
      private module Law = Read.Verified laws using (forward; normalized-warrant)

      agrees : ∀ {t} (h : G.Has s A t) → normal h ≡ O.normalize (raw h)
      agrees {t} h i = L.nf t , Law.normalized-warrant V h i

      -- Fix any written equation. Two independently authored residents
      -- have equal checked normal receipts exactly when they have a
      -- warrant path over that equation at every paid open environment.
      classify : ∀ {t u} (e : t L.≈ u) (h : G.Has s A t) (k : G.Has s A u) →
        Carries e h k ≃ (normal h ≡ normal k)
      classify e h k = classify-origin e h k ∙ₑ pathToEquiv (λ i → agrees h (~ i) ≡ agrees k (~ i))

      reflect : ∀ {t u} (h : G.Has s A t) (k : G.Has s A u) → normal h ≡ normal k →
        Σ[ e ∈ t L.≈ u ] Carries e h k
      reflect {t} {u} h k p = e , invEq (classify e h k) p
        where e = Sound.readback-complete t u (cong fst p)

      step : ∀ {t u} (e : P.Step t u) (h : G.Has s A t) → normal h ≡ normal (R.preserves V e h)
      step e h = fst (classify (P.equation e) h (R.preserves V e h)) (Law.forward V e h)

      -- A screenshot may stop either branch at an arbitrary intermediate
      -- redex. The two separately reconstructed endpoints rejoin with
      -- both their code and their returned warrants.
      rejoin : ∀ {t u v} (e : P.Step t u) (f : P.Step t v) (h : G.Has s A t) →
        normal (R.preserves V e h) ≡ normal (R.preserves V f h)
      rejoin e f h = sym (step e h) ∙ step f h

      repeat : ∀ {t} (h : G.Has s A t) → normal (R.readback V h) ≡ normal h
      repeat {t} h = sym (step (P.normalize t) h)
