{-# OPTIONS --cubical --safe --guardedness #-}
module ResidentClockRelation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Int using (ℤ; pos; _+_; _·_; ·Comm; ·suc→0; 0≢1-ℤ)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (tt)
import Cubical.HITs.S1.Base as Circle
import ReflectedWindingClassification as W
import ReflectedWindingRealization as Source
import ResidentProtocol

-- Can a closed source program supply the generator of an involutive clock
-- on every reply family? Its operation at a family is the interpreter's
-- own run, which may inspect contextual code and compute the route.
module Action (t : W.Resident) where
  open W.N using (Family)
  step : (F : Family) → F Circle.base → F Circle.base
  step = W.N.run {tt} {tt} t

  route : Circle.ΩS¹
  route = W.N.route {tt} {tt} t

  Twice : Type₁
  Twice = (F : Family) (u : F Circle.base) → step F (step F u) ≡ u

  -- A relation on observed clock paths induces a homotopy on every
  -- ticket, even when the ticket type has nontrivial higher paths.
  implements-square : route ∙ route ≡ refl → Twice
  implements-square sq F u =
    sym (W.N.represents {tt} {tt} t F (step F u))
    ∙ cong (subst F route) (sym (W.N.represents {tt} {tt} t F u))
    ∙ sym (substComposite F route route u)
    ∙ cong (λ p → subst F p u) sq
    ∙ substRefl {B = F} u

  -- One signed result suffices to refute the relation. The degree of
  -- the route lies in ℤ, which has no nonzero element of order two.
  helix-detects : step Circle.helix (step Circle.helix (pos 0)) ≡ pos 0 → W.degree t ≡ pos 0
  helix-detects h = ·suc→0 d 1 (·Comm d (pos 2) ∙ twice-zero)
    where
    d = W.degree t
    open import Cubical.Data.Int using (pos0+)
    twice-zero : d + d ≡ pos 0
    twice-zero = cong (_+ d) (pos0+ d ∙ sym (W.on-ticket t (pos 0)))
      ∙ sym (W.on-ticket t (step Circle.helix (pos 0))) ∙ h

  implies-zero : Twice → W.degree t ≡ pos 0
  implies-zero twice = helix-detects (twice Circle.helix (pos 0))

  zero-fills : W.degree t ≡ pos 0 → route ∙ route ≡ refl
  zero-fills zero = cong₂ _∙_ idle idle ∙ sym (Cubical.Foundations.GroupoidLaws.rUnit refl)
    where
    idle : route ≡ refl
    idle = sym (Circle.decodeEncode Circle.base route) ∙ cong Circle.intLoop zero

  -- A destination cut can depend on the returned ticket; the next
  -- method can issue further commands there. Its repair is a path of
  -- actual programs over the moving cut. A chosen play travels along
  -- that path and its returned value lives at the transported endpoint.
  module Resume {w c r a} (S : ResidentProtocol.Signature w c r)
    (F : Family) (at : F Circle.base → ResidentProtocol.Signature.World S)
    (Result : ResidentProtocol.Signature.World S → Type a) where
    module P = ResidentProtocol.Protocol S
    module With (k : (u : F Circle.base) → P.Program Result (at u))
                (u : F Circle.base) (paid : step F (step F u) ≡ u) where
      residual : PathP (λ i → P.Program Result (at (paid i))) (k (step F (step F u))) (k u)
      residual i = k (paid i)

      response : P.Play (k (step F (step F u))) → P.Play (k u)
      response ρ = transport (λ i → P.Play (residual i)) ρ

      finish : (ρ : P.Play (k (step F (step F u)))) →
        P.end (k (step F (step F u))) ρ ≡ P.end (k u) (response ρ)
      finish ρ i = P.end (residual i) (transport-filler (λ j → P.Play (residual j)) ρ i)

      result : (ρ : P.Play (k (step F (step F u)))) → PathP (λ i → Result (finish ρ i))
        (P.value (k (step F (step F u))) ρ) (P.value (k u) (response ρ))
      result ρ i = P.value (residual i) (transport-filler (λ j → P.Play (residual j)) ρ i)

-- A single named source program, including its actual winding ticket,
-- rules out any uniform involution for a forward turn.
module Forward = Action (W.realize (pos 1))

one-turn-will-not-square : Forward.Twice → ⊥
one-turn-will-not-square twice = 0≢1-ℤ
  (sym (Forward.implies-zero twice) ∙ Source.degree-realize (pos 1))
