{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativePaidCutJoin where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; fiber)
open import Cubical.Data.Bool using (Bool; false; true; not; notnot; not≢const)
open import Cubical.Data.Empty using (⊥)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import TwoPort as Port
import FiberGrowthJoin as Join
import GenerativePaidCutClock as Cut

-- Each history carries back the observable bit of a paid, eta-expanded
-- resident. At the common cut only the second branch changes chart.
physical : Join.Joined → Port.TwoPort
physical (inl _) = Port.standard
physical (inr _) = Port.standard
physical (push false i) = Port.standard
physical (push true i) = Port.swap i

Ticket : Join.Joined → Type₀
Ticket z = Port.Address (physical z)

private module Here = Join.At Ticket using (arrive; common)

chosen : (branch : Bool) → Ticket (inl branch)
chosen false = Cut.arrival refl
chosen true = Cut.arrival Port.swap

Regraft : ((b : Bool) → Ticket (inl b)) → Type₀
Regraft f = fiber (λ (section : (z : Join.Joined) → Ticket z) b → section (inl b)) f

-- The stored branch results differ, but the second seam switches the
-- arriving address a second time. The inverse classification supplies
-- a complete section and proves it restricts to the selected histories.
coalesce : Regraft chosen
coalesce = invEq (Here.common chosen) (left-result ∙ sym right-result)
  where
  left-result : Here.arrive chosen false ≡ Cut.start
  left-result = transportRefl (Cut.arrival refl) ∙ sym (Cut.carried-bit refl)
    ∙ substRefl {B = Port.Address} {x = Port.standard} Cut.start

  right-result : Here.arrive chosen true ≡ Cut.start
  right-result = Port.rename (Cut.arrival Port.swap)
    ∙ cong not (sym (Cut.carried-bit Port.swap) ∙ Port.rename Cut.start) ∙ notnot Cut.start

distinguished : chosen true ≡ chosen false → ⊥
distinguished = Cut.different-arrivals

-- Copying the very same saved bit to BOTH history slots now fails:
-- the two seam transports disagree when the fresh case is read.
cannot-copy : (bit : Bool) → Regraft (λ _ → bit) → ⊥
cannot-copy bit saved = not≢const bit (sym (Port.rename bit)
  ∙ sym (fst (Here.common (λ _ → bit)) saved) ∙ transportRefl bit)
