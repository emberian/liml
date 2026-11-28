{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedWindingClassification where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Int using (ℤ; _+_; _-_; inj-z+; discreteℤ)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import Cubical.HITs.S1.Base as Circle
import ReflectedParametricGrowth
import ReflectedTicketNaturality
import ReflectedWinding

open ReflectedParametricGrowth.Clock using (Old; old-winding; fresh-winding)
open ReflectedParametricGrowth.Clock.E using (Grown)
module W = ReflectedWinding.Closed using (observe; replay; recover; carry-replay)
module N = ReflectedTicketNaturality.For.At Unit (λ _ _ → Unit) Old using (Resident; route; run; represents; Family; same-action; same-route; From; along; route-along)

Resident : Type₀
Resident = N.Resident tt tt

-- The input can be any closed term at this interface, including terms
-- built with contextual code, Boolean elimination and dependent coercions.
degree : Resident → ℤ
degree t = Circle.winding (N.route {tt} {tt} t)

private
  replay-route : (t : Resident) → cong W.observe (W.replay (degree t)) ≡ N.route {tt} {tt} t
  replay-route t = W.recover (Circle.intLoop (degree t)) ∙ Circle.decodeEncode Circle.base (N.route {tt} {tt} t)

-- The helix ticket remembers the action of every turn, with either sign.
on-ticket : (t : Resident) (z : ℤ) → N.run {tt} {tt} t Circle.helix z ≡ z + degree t
on-ticket t z = sym (N.represents {tt} {tt} t Circle.helix z)
              ∙ cong (λ p → subst Circle.helix p z) (sym (replay-route t))
              ∙ W.carry-replay (degree t) z

-- The same source program acts on both channels of the grown fiber. Its
-- degree is fixed; which action that degree induces depends on the channel.
on-old : (t : Resident) (z : ℤ) → N.run {tt} {tt} t Grown (inl z) ≡ inl (z + degree t)
on-old t z = sym (N.represents {tt} {tt} t Grown (inl z))
           ∙ cong (λ p → subst Grown p (inl z)) (sym (replay-route t))
           ∙ old-winding (degree t) z

on-fresh : (t : Resident) (z : ℤ) → N.run {tt} {tt} t Grown (inr z) ≡ inr (z - degree t)
on-fresh t z = sym (N.represents {tt} {tt} t Grown (inr z))
             ∙ cong (λ p → subst Grown p (inr z)) (sym (replay-route t))
             ∙ fresh-winding (degree t) z

-- A single ticket at any chosen cut detects the entire action.
detect : (t s : Resident) (z : ℤ) → N.run {tt} {tt} t Circle.helix z ≡ N.run {tt} {tt} s Circle.helix z →
         degree t ≡ degree s
detect t s z h = inj-z+ {z = z} (sym (on-ticket t z) ∙ h ∙ on-ticket s z)

SameAction : Resident → Resident → Type₁
SameAction t s = (F : N.Family) (u : F Circle.base) → N.run {tt} {tt} t F u ≡ N.run {tt} {tt} s F u

complete : (t s : Resident) → degree t ≡ degree s → SameAction t s
complete t s h = N.same-action {tt} {tt} t s
  (sym (Circle.decodeEncode Circle.base (N.route {tt} {tt} t)) ∙ cong Circle.intLoop h
    ∙ Circle.decodeEncode Circle.base (N.route {tt} {tt} s))

same-action? : (t s : Resident) → Dec (SameAction t s)
same-action? t s with discreteℤ (degree t) (degree s)
... | yes h = yes (complete t s h)
... | no d = no (λ agrees → d (cong Circle.winding (N.same-route {tt} {tt} t s agrees)))

private module U = ReflectedWinding.Routes (N.From tt) ReflectedWinding.S.empty tt* using (observe; turns; replay; count-replay)

-- Source-level signed powers realize every observational class.
realize : ℤ → Resident
realize n = N.along {tt} {tt} (U.replay n)
