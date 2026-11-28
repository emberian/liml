{-# OPTIONS --cubical --safe --guardedness #-}
module GrowingClockDescent where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; _∙ₑ_; idEquiv; invEquiv; equivΠ; equivΠCod)
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Int using (ℤ; pos; _+_; _-_; 0≢1-ℤ)
open import Cubical.Data.Sigma using (_×_; ≃-×)
open import Cubical.Data.Sum using (inl; inr; Π⊎≃)
open import Cubical.Data.Empty.Base using (⊥)
import Cubical.HITs.S1.Base as Circle
import GrowingClockContinuations as Growth
import SignedClockOrbit

module At (warrant : ℤ) where
  open Growth.Echo warrant

  module For {ℓ} (Y : Type ℓ) (read : Ticket → Y) where
    module O = Observe Y read
    module R = O.R
    module Phase = SignedClockOrbit.Descent (λ _ → Y)

    private
      left right : ℤ → Y
      left z = read (inl z)
      right z = read (inr z)

      split : Iso O.Reconstruction (fiber R.restrict left × fiber R.restrict right)
      split .Iso.fun (k , p) = ((λ b → k (inl b)) , (λ i z → p i (inl z))) ,
                               ((λ b → k (inr b)) , (λ i z → p i (inr z)))
      split .Iso.inv ((k , p) , (l , q)) .fst (inl b) = k b
      split .Iso.inv ((k , p) , (l , q)) .fst (inr b) = l b
      split .Iso.inv ((k , p) , (l , q)) .snd i (inl z) = p i z
      split .Iso.inv ((k , p) , (l , q)) .snd i (inr z) = q i z
      split .Iso.rightInv _ = refl
      split .Iso.leftInv (k , p) i .fst (inl b) = k (inl b)
      split .Iso.leftInv (k , p) i .fst (inr b) = k (inr b)
      split .Iso.leftInv (k , p) i .snd j (inl z) = p j (inl z)
      split .Iso.leftInv (k , p) i .snd j (inr z) = p j (inr z)

      back : ℤ ≃ ℤ
      back = isoToEquiv (iso (_- pos 2) (_+ pos 2) cancel-back cancel-forth)

      turn-around : ((z : ℤ) → right (z - pos 2) ≡ right z) ≃ R.Pays right
      turn-around = equivΠ {B' = λ z → right (z + pos 2) ≡ right z} back λ z →
        isoToEquiv (iso sym sym (λ _ → refl) (λ _ → refl))
        ∙ₑ pathToEquiv (λ i → right (cancel-forth z (~ i)) ≡ right (z - pos 2))

    -- Rewriting the evaluator's result and reversing the new chart's
    -- orientation are equivalences even when a payment has its own paths.
    unpack : O.Survives ≃ (R.Pays left × R.Pays right)
    unpack = Π⊎≃ ∙ₑ ≃-×
      (equivΠCod λ z → pathToEquiv (λ i → read (L.old-result-after-turn (pos 2) z i) ≡ left z))
      ((equivΠCod λ z → pathToEquiv (λ i → read (L.fresh-result-after-turn (pos 2) z i) ≡ right z))
       ∙ₑ turn-around)

    -- Both sides retain the chosen path at every signed answer. A
    -- proof-reading continuation can distinguish different repairs.
    classify : O.Reconstruction ≃ O.Survives
    classify = isoToEquiv split ∙ₑ ≃-× (Phase.classify left) (Phase.classify right) ∙ₑ invEquiv unpack

  -- Fixed display on both channels, including after every clock change.
  -- A rehydrated callback consumes the proof that this display returned.
  constant-display : Ticket → Circle.S¹
  constant-display _ = Circle.base

  module Display = Observe Circle.S¹ constant-display
  module D = For Circle.S¹ constant-display

  choices : Display.Reconstruction ≃ (Ticket → ℤ)
  choices = D.classify ∙ₑ equivΠCod λ _ → isoToEquiv Circle.ΩS¹Isoℤ

  idle fresh-turn : Display.Survives
  idle _ = refl
  fresh-turn (inl _) = refl
  fresh-turn (inr _) = Circle.loop

  same-old : (z : ℤ) → idle (inl z) ≡ fresh-turn (inl z)
  same-old _ = refl

  continue : Display.Survives → ℤ
  continue h = subst Circle.helix (h (inr (pos 0))) (pos 0)

  paid-results-differ : continue idle ≡ continue fresh-turn → ⊥
  paid-results-differ = 0≢1-ℤ
