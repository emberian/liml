{-# OPTIONS --cubical --safe --guardedness #-}
module InternalClock where

open import Cubical.Foundations.Prelude
import ReflectedIdentity

-- Read a remote proof of conversion between two quoted occurrences of the
-- very same clock, internalize that receipt, and transport a lower ticket.
-- The observed offset recovers the signed winding supplied by the caller.
module ClockRoundtrip where
  open import Cubical.Data.Unit.Base using (Unit)
  open import Cubical.Data.Int using (ℤ; _+_)
  import Cubical.HITs.S1.Base as Circle
  import ReflectedWinding as W
  module I = ReflectedIdentity.Reflection Unit (λ _ _ → Unit)
  module E = I.Read Circle.S¹ Circle.helix (λ _ q → q) (λ _ → Circle.base) (λ _ _ _ → Circle.loop)
  module S = W.S

  module At (Γ : S.Con) (γ : W.M.Env Γ) where
    module C = W.At Γ γ

    received : ℤ → S.Tm Γ (S.idT (S.name Γ) (S.key C.origin) (S.key C.origin))
    received n = I.consume {Γ = Γ} {a = S.name Γ} {s = S.key C.origin} {t = S.key C.origin} (cong (S.key {Γ}) (C.replay n))

    observed : (n z : ℤ) → subst Circle.helix (W.M.val (received n) γ) z ≡ z + n
    observed n z = cong (λ p → subst Circle.helix p z) (E.received-exact {Γ = Γ} {a = S.name Γ} {s = S.key C.origin} {t = S.key C.origin} (cong (S.key {Γ}) (C.replay n)) γ)
                 ∙ C.carry-replay n z
