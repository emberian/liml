{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeDependentPullback where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst)
open import GenerativeMaskDescent using (Pullback)

module Square {ℓ} {U W E C : Type ℓ} (f : W → C) (g : E → C) (e : U ≃ Pullback f g) where
  west : U → W
  west u = fst (fst (fst e u))

  east : U → E
  east u = snd (fst (fst e u))

  track : (u : U) → f (west u) ≡ g (east u)
  track u = snd (fst e u)

  west-only : (A : W → Type ℓ) →
    (Σ[ u ∈ U ] A (west u)) ≃ Pullback (λ (w : Σ W A) → f (fst w)) g
  west-only A = Σ-cong-equiv-fst {B = λ z → A (fst (fst z))} e ∙ₑ isoToEquiv (iso
    (λ { (((w , t) , p) , a) → ((w , a) , t) , p })
    (λ { (((w , a) , t) , p) → ((w , t) , p) , a })
    (λ _ → refl) (λ _ → refl))

  east-only : (A : E → Type ℓ) →
    (Σ[ u ∈ U ] A (east u)) ≃ Pullback f (λ (t : Σ E A) → g (fst t))
  east-only A = Σ-cong-equiv-fst {B = λ z → A (snd (fst z))} e ∙ₑ isoToEquiv (iso
    (λ { (((w , t) , p) , a) → (w , t , a) , p })
    (λ { ((w , t , a) , p) → ((w , t) , p) , a })
    (λ _ → refl) (λ _ → refl))

  on-west : (H : C → Type ℓ) → (Σ[ w ∈ W ] H (f w)) → Σ C H
  on-west H (w , h) = f w , h

  on-east : (H : C → Type ℓ) → (Σ[ t ∈ E ] H (g t)) → Σ C H
  on-east H (t , h) = g t , h

  -- A shared declaration carries both its arriving field and the way
  -- that field followed the already chosen path between old worlds.
  Carry : (C → Type ℓ) → Type ℓ
  Carry H = (z : Pullback f g) (h : H (f (fst (fst z)))) → singlP (λ i → H (snd z i)) h

  standard : (H : C → Type ℓ) → Carry H
  standard H z h = subst H (snd z) h , subst-filler H (snd z) h

  -- For a field consisting of a raw slot and its proof, both receivers
  -- see exactly the same new raw slot, including along the track.
  retain : (V : Type ℓ) (P : C → V → Type ℓ) → Carry (λ c → Σ V (P c))
  retain V P z (x , h) = (x , transport line h) , (λ i → x , transport-filler line h i)
    where line = λ i → P (snd z i) x

  module Common (H : C → Type ℓ) (carry : Carry H) where
    private
      Over = Σ[ z ∈ Pullback f g ] H (f (fst (fst z)))
      Extended = Pullback (on-west H) (on-east H)

      split : Over → Extended
      split (z@((w , t) , p) , h) =
        ((w , h) , t , fst paid) , (λ i → p i , snd paid i)
        where paid = carry z h

      join : Extended → Over
      join (((w , h) , t , _) , q) = ((w , t) , cong fst q) , h

      -- An alternative payment lives in the same dependent singleton
      -- once its source and the complete base path have been fixed.
      -- While comparing them the archived base path stays pointwise fixed.
      again : (b : Extended) → split (join b) ≡ b
      again (((w , h) , t , k) , q) i =
        ((w , h) , t , fst (line i)) , (λ j → fst (q j) , snd (line i) j)
        where
        p = cong fst q
        line = isContr→isProp (isContrSinglP (λ i → H (p i)) h)
          (carry ((w , t) , p) h) (k , cong snd q)

    extend : (Σ[ u ∈ U ] H (f (west u))) ≃ Extended
    extend = Σ-cong-equiv-fst {B = λ z → H (f (fst (fst z)))} e
      ∙ₑ isoToEquiv (iso split join again (λ _ → refl))

  shared : (H : C → Type ℓ) (carry : Carry H) →
    (Σ[ u ∈ U ] H (f (west u))) ≃ Pullback (on-west H) (on-east H)
  shared = Common.extend
