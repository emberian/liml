{-# OPTIONS --cubical --safe --guardedness #-}
module GrowingClockContinuations where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isPropΠ; isSetΠ)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.Int using (ℤ; pos; isOdd; _+_; _-_; predℤ; sucℤ; predSuc; sucPred; injPos)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
import SignedClockReadout
import ReflectedParametricGrowth as Growth

-- Reopen the existing graded source echo. The receipt is constructed
-- from its old warrant and the selected answer in the grown family.
module Echo (warrant : ℤ) where
  module G = Growth.Clock
  module L = G.Live warrant
  Ticket = ℤ ⊎ ℤ
  View = Bool ⊎ Bool

  result : ℤ → Ticket → Ticket
  result n v = G.E.Right.P.value L.GrownEcho.program
    (L.GrownEcho.run (subst G.E.Grown (cong G.W.observe (G.W.replay n)) v))

  view : Ticket → View
  view (inl z) = inl (isOdd z)
  view (inr z) = inr (isOdd z)

  -- What happens to any authored readout of the actual return when
  -- the chart is allowed to identify two turns with staying put?
  module Observe {ℓ} (Y : Type ℓ) (read : Ticket → Y) where
    module R = SignedClockReadout.Readout (λ _ → Y)

    Survives = (v : Ticket) → read (result (pos 2) v) ≡ read v
    Reconstruction = fiber (λ (k : View → Y) v → k (view v)) read

    private
      left : ℤ → Y
      left z = read (inl z)
      right : ℤ → Y
      right z = read (inr z)

      -- A reversed clock interchanges the endpoints of each payment.
      cancel-back : (z : ℤ) → (z + pos 2) - pos 2 ≡ z
      cancel-back z = cong predℤ (predSuc (sucℤ z)) ∙ predSuc z
      cancel-forth : (z : ℤ) → (z - pos 2) + pos 2 ≡ z
      cancel-forth z = cong sucℤ (sucPred (predℤ z)) ∙ sucPred z

    -- Existing evidence for every old answer is exactly the first
    -- family of payments. Growth adds the second, oppositely oriented
    -- family. Both obligations are over *all* signed answers.
    payments : Survives → R.Pays left × R.Pays right
    payments h = (λ z → sym (cong read (L.old-result-after-turn (pos 2) z)) ∙ h (inl z)) ,
      λ z → sym (h (inr (z + pos 2)))
          ∙ cong read (L.fresh-result-after-turn (pos 2) (z + pos 2))
          ∙ cong right (cancel-back z)

    resume : R.Pays left × R.Pays right → Survives
    resume (l , r) (inl z) = cong read (L.old-result-after-turn (pos 2) z) ∙ l z
    resume (l , r) (inr z) = cong read (L.fresh-result-after-turn (pos 2) z)
      ∙ sym (r (z - pos 2)) ∙ cong right (cancel-forth z)

    restrict : (View → Y) → Ticket → Y
    restrict k v = k (view v)

    decode : (Ticket → Y) → View → Y
    decode k (inl b) = R.recover (λ z → k (inl z)) b
    decode k (inr b) = R.recover (λ z → k (inr z)) b

    decoded : Survives → Reconstruction
    decoded h = decode read , funExt agree
      where
      agree : (v : Ticket) → decode read (view v) ≡ read v
      agree (inl z) = R.realizes left (fst (payments h)) z
      agree (inr z) = R.realizes right (snd (payments h)) z

    observed : Reconstruction → Survives
    observed (k , eq) = resume
      (R.necessary left ((λ b → k (inl b)) , funExt (λ z → funExt⁻ eq (inl z))) ,
       R.necessary right ((λ b → k (inr b)) , funExt (λ z → funExt⁻ eq (inr z))))

    classify : isSet Y → Reconstruction ≃ Survives
    classify setY = propBiimpl→Equiv unique (isPropΠ (λ _ → setY _ _)) observed decoded
      where
      ret : (k : View → Y) (v : View) → decode (restrict k) v ≡ k v
      ret k (inl b) = funExt⁻ (R.recovers (λ x → k (inl x))) b
      ret k (inr b) = funExt⁻ (R.recovers (λ x → k (inr x))) b
      unique : isProp Reconstruction
      unique (k , p) (l , q) = Σ≡Prop (λ _ → isSetΠ (λ _ → setY) _ _)
        (sym (funExt (ret k)) ∙ cong decode (p ∙ sym q) ∙ funExt (ret l))

  -- A readout that always accepts the old channel and reads the signed
  -- value on the new one. Two turns distinguish one concrete new play.
  signed-fresh : Ticket → ℤ
  signed-fresh (inl _) = pos 0
  signed-fresh (inr z) = z

  every-old-paid : (z : ℤ) → signed-fresh (result (pos 2) (inl z)) ≡ signed-fresh (inl z)
  every-old-paid z = cong signed-fresh (L.old-result-after-turn (pos 2) z)

  born-square : Observe.Survives ℤ signed-fresh → ⊥
  born-square h = snotz (injPos
    (sym (h (inr (pos 2))) ∙ cong signed-fresh (L.fresh-result-after-turn (pos 2) (pos 2))))
