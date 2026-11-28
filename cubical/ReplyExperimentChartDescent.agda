{-# OPTIONS --cubical --safe --guardedness #-}
module ReplyExperimentChartDescent where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; equivΠCod; fiber; invEquiv)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Function using (2-Constant; 3-Constant)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Data.Sigma using (Σ-cong-equiv-fst; Σ-cong-equiv-snd; fiberProjEquiv)
open import Cubical.HITs.PropositionalTruncation as Tr using (∥_∥₁; ∣_∣₁; squash₁)

-- A site may contain chart parameters, its eligibility evidence at this cut
-- and the actual branch receipt. A target may itself have higher paths.
-- Joint coverage asks for *mere* existence of a site over every target.
module Cover {u v} {Site : Type u} {Target : Type v} (image : Site → Target)
  (cover : (y : Target) → ∥ fiber image y ∥₁) where
  module For {e} (P : Target → Type e) where
    Section = (y : Target) → P y
    Local = (x : Site) → P (image x)
    AtTarget = (y : Target) → fiber image y → P y

    restrict : Section → Local
    restrict s x = s (image x)

    -- Both local observations can now be compared at the same target
    -- even when the two chart images agree only along a specified path.
    arrive : Local → AtTarget
    arrive l y (x , p) = subst P p (l x)

    private
      forget : AtTarget → Local
      forget h x = h (image x) (x , refl)

      anchor : Local ≃ AtTarget
      anchor = isoToEquiv (iso arrive forget
        (λ h → funExt λ y → funExt λ { (x , p) →
          J (λ z q → subst P q (forget h x) ≡ h z (x , q)) (substRefl {B = P} (forget h x)) p })
        (λ h → funExt λ x → substRefl {B = P} (h x)))

      constant : Section → AtTarget
      constant f y _ = f y

      arrives : ∀ f → constant f ≡ arrive (restrict f)
      arrives f = funExt λ y → funExt λ { (x , p) →
        J (λ z q → f z ≡ subst P q (f (image x))) (sym (substRefl {B = P} (f (image x)))) p }

    -- This description retains *all* coherence for arbitrary evidence:
    -- a forecast must factor over the merely inhabited space of origins.
    coherent : Section ≃ ((y : Target) → ∥ fiber image y ∥₁ → P y)
    coherent = isoToEquiv (iso (λ f y _ → f y) (λ h y → h y (cover y))
      (λ h → funExt λ y → funExt λ z → cong (h y) (squash₁ (cover y) z)) (λ _ → refl))

    Pairwise : AtTarget → Type _
    Pairwise h = ∀ y → 2-Constant (h y)
    Triangles : AtTarget → Type _
    Triangles h = ∀ y → 3-Constant (h y)

    private
      distribute : ∀ {w} {B : (y : Target) → (fiber image y → P y) → Type w} →
        ((y : Target) → Σ (fiber image y → P y) (B y)) ≃ (Σ AtTarget (λ h → (y : Target) → B y (h y)))
      distribute = isoToEquiv (iso (λ f → (λ y → fst (f y)) , λ y → snd (f y))
        (λ z y → fst z y , snd z y) (λ _ → refl) (λ _ → refl))

    set-sections : (∀ y → isSet (P y)) → Section ≃ Σ AtTarget Pairwise
    set-sections set = coherent ∙ₑ equivΠCod (λ y → Tr.trunc→Set≃ (set y)) ∙ₑ distribute

    groupoid-sections : (∀ y → isGroupoid (P y)) → Section ≃ Σ AtTarget Triangles
    groupoid-sections gpd = coherent ∙ₑ equivΠCod (λ y → Tr.trunc→Gpd≃ (gpd y)) ∙ₑ distribute

    -- Fix the authored local sections, including which paths certify the
    -- chart images. The remaining data are exactly these compatibility laws.
    private
      compare : ∀ f l → (restrict f ≡ l) ≃ (constant f ≡ arrive l)
      compare f l = congEquiv anchor ∙ₑ compPathlEquiv (arrives f)

    glue-set : (set : ∀ y → isSet (P y)) (l : Local) → fiber restrict l ≃ Pairwise (arrive l)
    glue-set set l = Σ-cong-equiv-snd (λ f → compare f l)
      ∙ₑ Σ-cong-equiv-fst {B = λ z → fst z ≡ arrive l} (set-sections set)
      ∙ₑ invEquiv (fiberProjEquiv AtTarget Pairwise (arrive l))

    glue-groupoid : (gpd : ∀ y → isGroupoid (P y)) (l : Local) → fiber restrict l ≃ Triangles (arrive l)
    glue-groupoid gpd l = Σ-cong-equiv-snd (λ f → compare f l)
      ∙ₑ Σ-cong-equiv-fst {B = λ z → fst z ≡ arrive l} (groupoid-sections gpd)
      ∙ₑ invEquiv (fiberProjEquiv AtTarget Triangles (arrive l))

    glue-proposition : (∀ y → isProp (P y)) → Local → Section
    glue-proposition prop l y = Tr.rec (prop y) (arrive l y) (cover y)
