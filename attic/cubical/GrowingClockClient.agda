{-# OPTIONS --cubical --safe --guardedness #-}
module GrowingClockClient where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int using (ℤ; pos; _+_; 0≢1-ℤ)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.Data.Sum.Base using (inr)
import Cubical.HITs.S1.Base as Circle
import ResidentProtocol as RP
import GrowingClockContinuations as Growth
import GrowingClockDescent as Descent
import GrowingClockEquivariance as Equivariance

-- The public cut records the windings actually consumed by this caller.
-- An advance steps the hidden signed echo and leaves this cut untouched.
-- The following command and its eventual result type can depend on the
-- public cut and on the proof read by a previous command.
data Command : Type where advance inspect : Command

interaction : RP.Signature ℓ-zero ℓ-zero ℓ-zero
RP.Signature.World interaction = ℤ
RP.Signature.Command interaction _ = Command
RP.Signature.Answer interaction _ advance = Unit
RP.Signature.Answer interaction _ inspect = Circle.ΩS¹
RP.Signature.next interaction n advance _ = n
RP.Signature.next interaction n inspect payment = n + Circle.winding payment
module P = RP.Protocol interaction

module At (warrant : ℤ) where
  open Growth.Echo warrant
  open Descent.At warrant using (module Display)
  module E = Equivariance.At warrant

  module Server (h : Display.Survives) where
    live : ∀ {ℓ n} {Y : ℤ → Type ℓ} (p : P.Program Y n) → Ticket → P.Play p
    live (P.ret _) _ = tt*
    live (P.call inspect k) v = h v , live (k (h v)) v
    live (P.call advance k) v = tt , live (k tt) (result (pos 1) v)

    saved : ∀ {ℓ n} {Y : ℤ → Type ℓ} (p : P.Program Y n) → Circle.ΩS¹ → P.Play p
    saved (P.ret _) _ = tt*
    saved (P.call inspect k) payment = payment , saved (k payment) payment
    saved (P.call advance k) payment = tt , saved (k tt) payment

    -- The client can choose its next operation on the actual inspected
    -- loop, revisit it arbitrarily often, or stop. The equality contains
    -- each subsequent reply in the dependent type of the branch taken.
    replay : E.Stable h → ∀ {ℓ n} {Y : ℤ → Type ℓ} (p : P.Program Y n) (v : Ticket) →
      live p v ≡ saved p (h v)
    replay stable (P.ret _) v = refl
    replay stable (P.call inspect k) v = cong (h v ,_) (replay stable (k (h v)) v)
    replay stable (P.call advance k) v = cong (tt ,_)
      (replay stable (k tt) (result (pos 1) v) ∙ cong (saved (k tt)) (stable v))

    -- When different receipts end at different public cuts, replay must
    -- give a dependent path in the resulting type at those cuts.
    value : (s : E.Stable h) → ∀ {ℓ n} {Y : ℤ → Type ℓ} (p : P.Program Y n) (v : Ticket) →
      PathP (λ i → Y (P.end p (replay s p v i)))
        (P.value p (live p v)) (P.value p (saved p (h v)))
    value s p v i = P.value p (replay s p v i)

    ask-again : P.Program (λ _ → ℤ) (pos 0)
    ask-again = P.call advance λ _ → P.call inspect λ payment → P.ret (Circle.winding payment)

    -- One openable two-command query is enough for necessity. Winding
    -- detects equality of all the proof-valued replies in this protocol.
    detects : ((v : Ticket) → P.value ask-again (live ask-again v) ≡
                              P.value ask-again (saved ask-again (h v))) → E.Stable h
    detects same v = sym (Circle.decodeEncode Circle.base _)
      ∙ cong Circle.intLoop (same v) ∙ Circle.decodeEncode Circle.base _

  module Counter = Server E.one-fresh-cut

  opened-fresh : P.value Counter.ask-again (Counter.live Counter.ask-again (inr (pos 0))) ≡ pos 0
  opened-fresh = cong (λ v → Circle.winding (E.one-fresh-cut v)) (L.fresh-result-after-turn (pos 1) (pos 0))

  replayed-historical : P.value Counter.ask-again
    (Counter.saved Counter.ask-again (E.one-fresh-cut (inr (pos 0)))) ≡ pos 1
  replayed-historical = refl

  distinguishes : P.value Counter.ask-again (Counter.live Counter.ask-again (inr (pos 0))) ≡
    P.value Counter.ask-again (Counter.saved Counter.ask-again (E.one-fresh-cut (inr (pos 0)))) → ⊥
  distinguishes eq = 0≢1-ℤ (sym opened-fresh ∙ eq ∙ replayed-historical)
