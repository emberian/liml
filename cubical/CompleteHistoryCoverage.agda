{-# OPTIONS --cubical --safe --guardedness #-}
module CompleteHistoryCoverage where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; isEquiv; isPropIsEquiv; invEq; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isPropΠ)
import Cubical.HITs.PropositionalTruncation as Tr

-- An old run can have several presentations at the new cut. For a
-- truth-valued specification a merely available presentation suffices.
module Along {a b} {Old : Type a} {New : Type b} (carry : Old → New) where
  Ancestry : New → Type (ℓ-max a b)
  Ancestry r = Tr.∥ fiber carry r ∥₁

  Covers = (r : New) → Ancestry r

  restrict : ∀ {e} (F : New → Type e) → ((r : New) → F r) → (h : Old) → F (carry h)
  restrict F p h = p (carry h)

  Preserves : (e : Level) → Type _
  Preserves e = (F : New → Type e) → ((r : New) → isProp (F r)) → isEquiv (restrict F)

  lift-truth : ∀ {e} → Covers → Preserves e
  lift-truth cover F mere = snd (propBiimpl→Equiv (isPropΠ mere) (isPropΠ (λ h → mere (carry h)))
    (restrict F) (λ saved r → Tr.rec (mere r)
      (λ { (h , match) → subst F match (saved h) }) (cover r)))

  -- One predicate witnesses necessity, without assuming that an
  -- ancestry test can decide either outcome at run time.
  ancestry-test : Preserves (ℓ-max a b) → Covers
  ancestry-test all = invEq (restrict Ancestry , all Ancestry (λ _ → Tr.isPropPropTrunc))
    (λ h → Tr.∣ h , refl ∣₁)

  universal : Covers ≃ Preserves (ℓ-max a b)
  universal = propBiimpl→Equiv (isPropΠ (λ _ → Tr.isPropPropTrunc))
    (isPropΠ λ F → isPropΠ λ _ → isPropIsEquiv (restrict F)) lift-truth ancestry-test
