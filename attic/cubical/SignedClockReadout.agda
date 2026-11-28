{-# OPTIONS --cubical --safe --guardedness #-}
module SignedClockReadout where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isPropΠ; isSetΠ; isOfHLevelPathP')
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Nat.Base using (zero; suc)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; isOdd; _+_)

-- Every signed turn is retained by the free clock. Quotienting a full
-- pair of turns leaves the two parity classes. The output type can itself
-- depend on which class the continuation resumes in.
same-parity : (z : ℤ) → isOdd (z + pos 2) ≡ isOdd z
same-parity (pos n) = refl
same-parity (negsuc zero) = refl
same-parity (negsuc (suc zero)) = refl
same-parity (negsuc (suc (suc n))) = refl

module Readout {ℓ} (Y : Bool → Type ℓ) where
  After = (b : Bool) → Y b
  Before = (z : ℤ) → Y (isOdd z)

  restrict : After → Before
  restrict k z = k (isOdd z)

  -- A payment identifies the two actual replies along the path of their
  -- (possibly dependent) result types. Every signed cut participates.
  Pays : Before → Type ℓ
  Pays k = (z : ℤ) → PathP (λ i → Y (same-parity z i)) (k (z + pos 2)) (k z)

  necessary : (k : Before) → fiber restrict k → Pays k
  necessary _ (l , h) = subst Pays h (λ z i → l (same-parity z i))

  recover : Before → After
  recover k false = k (pos 0)
  recover k true  = k (pos 1)

  -- The forward and backward chains have different boundary cases at
  -- zero. Reconstruction uses just one payment for each adjacent pair.
  realizes : (k : Before) → Pays k → (z : ℤ) → restrict (recover k) z ≡ k z
  realizes k h (pos zero) = refl
  realizes k h (pos (suc zero)) = refl
  realizes k h (pos (suc (suc n))) = realizes k h (pos n) ∙ sym (h (pos n))
  realizes k h (negsuc zero) = h (negsuc zero)
  realizes k h (negsuc (suc zero)) = h (negsuc (suc zero))
  realizes k h (negsuc (suc (suc n))) = realizes k h (negsuc n) ∙ h (negsuc (suc (suc n)))

  sufficient : (k : Before) → Pays k → fiber restrict k
  sufficient k h = recover k , funExt (realizes k h)

  recovers : (l : After) → recover (restrict l) ≡ l
  recovers l = funExt λ { false → refl ; true → refl }

  -- For set-valued observations both the exact payments and the
  -- compatible reconstructed continuation are unique when they exist.
  classify : ((b : Bool) → isSet (Y b)) → (k : Before) → fiber restrict k ≃ Pays k
  classify sets k = propBiimpl→Equiv unique (isPropΠ λ z → isOfHLevelPathP' 1 (sets (isOdd z)) _ _)
    (necessary k) (sufficient k)
    where
    unique : isProp (fiber restrict k)
    unique (l , h) (l′ , h′) = Σ≡Prop (λ _ → isSetΠ (λ z → sets (isOdd z)) _ _)
      (sym (recovers l) ∙ cong recover (h ∙ sym h′) ∙ recovers l′)
