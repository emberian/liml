{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeProjectionLogic where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; fiber; idEquiv; invEquiv; invEq; retEq; equivΠ; equivΠCod; equiv→)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-snd; curryEquiv)

graph : ∀ {ℓ} {X Y : Type ℓ} (f : X → Y) → X ≃ Σ Y (fiber f)
graph f = isoToEquiv (iso (λ x → f x , x , refl) (λ z → fst (snd z))
  (λ { (y , x , p) i → p i , x , (λ j → p (i ∧ j)) }) (λ _ → refl))

-- A displayed predicate can inspect the complete repaired world. The
-- left adjoint remembers which repair supplies its witness. The right
-- adjoint accepts each repair and returns evidence for that particular one.
module Along {ℓ} {Full Visible : Type ℓ} (project : Full → Visible) (Repairs : Visible → Type ℓ)
  (extensions : (y : Visible) → fiber project y ≃ Repairs y) where
  private
    presentation : Full ≃ Σ Visible Repairs
    presentation = graph project ∙ₑ Σ-cong-equiv-snd extensions

  restore : (y : Visible) → Repairs y → Full
  restore y r = fst (invEq (extensions y) r)

  private
    round : (x : Full) → restore (project x) (snd (fst presentation x)) ≡ x
    round x = cong fst (retEq (extensions (project x)) (x , refl))

    -- Quantifying over the repaired presentation is equivalent to
    -- quantifying over the original worlds, with their full evidence.
    sections : ∀ {l} (P : Visible → Full → Type l) →
      ((x : Full) → P (project x) x) ≃ ((y : Visible) (r : Repairs y) → P y (restore y r))
    sections P = equivΠ {B = λ x → P (project x) x}
      {B' = λ t → P (fst t) (restore (fst t) (snd t))}
      presentation (λ x → pathToEquiv (cong (P (project x)) (sym (round x)))) ∙ₑ curryEquiv

  pull : ∀ {l} → (Visible → Type l) → Full → Type l
  pull P x = P (project x)

  some : ∀ {l} → (Full → Type l) → Visible → Type (ℓ-max ℓ l)
  some Q y = Σ[ r ∈ Repairs y ] Q (restore y r)

  every : ∀ {l} → (Full → Type l) → Visible → Type (ℓ-max ℓ l)
  every Q y = (r : Repairs y) → Q (restore y r)

  left-adjoint : ∀ {l l′} (Q : Full → Type l) (P : Visible → Type l′) →
    ((y : Visible) → some Q y → P y) ≃ ((x : Full) → Q x → pull P x)
  left-adjoint Q P = equivΠCod (λ y → curryEquiv) ∙ₑ
    invEquiv (sections (λ y x → Q x → P y))

  right-adjoint : ∀ {l l′} (P : Visible → Type l) (Q : Full → Type l′) →
    ((x : Full) → pull P x → Q x) ≃ ((y : Visible) → P y → every Q y)
  right-adjoint P Q = sections (λ y x → P y → Q x) ∙ₑ
    isoToEquiv (iso (λ f y p r → f y r p) (λ f y r p → f y p r) (λ _ → refl) (λ _ → refl))

  -- Pointwise action on evidence is enough to execute these quantifiers
  -- on the higher proof families, including non-propositional predicates.
  some-map : ∀ {l l′} {P : Full → Type l} {Q : Full → Type l′} →
    ((x : Full) → P x → Q x) → (y : Visible) → some P y → some Q y
  some-map f y (r , p) = r , f (restore y r) p

  every-map : ∀ {l l′} {P : Full → Type l} {Q : Full → Type l′} →
    ((x : Full) → P x → Q x) → (y : Visible) → every P y → every Q y
  every-map f y p r = f (restore y r) (p r)
