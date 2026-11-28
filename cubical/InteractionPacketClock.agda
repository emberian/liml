{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionPacketClock where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; iso)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Int using (ℤ; pos; negsuc; _+_; _-_; 0≢1-ℤ)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing; map-Maybe)
open import Cubical.Data.Maybe.Properties using (just-inj)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.Data.Empty.Base using (⊥)
import Cubical.HITs.S1.Base as Circle
import InteractionPacket as P
import InteractionPacketAudit as Audit
import OpenImageWire as W
import ReflectedWindingClassification as R
import ReflectedWindingRealization as Normal
open import ReflectedParametricGrowth using (module Clock)
import InteractionFoliationObservation as O
import InteractionMachine as I

open import InteractionSignedWords public using (via; integer; loop-codec)

-- Words carry an executable normal form for any pure closed reflected
-- ticket transformer at this circle interface, up to its action on every
-- ticket family. This does not serialize the syntax tree of the term.
module Native = W.Closed integer
module Loops = W.Closed loop-codec

seal : R.Resident → W.Words
seal t = Native.save (R.degree t)

restore : W.Words → Maybe R.Resident
restore ws = map-Maybe R.realize (Native.load ws)

restores-action : (t : R.Resident) →
  Σ[ rebuilt ∈ R.Resident ] ((restore (seal t) ≡ just rebuilt) × R.SameAction rebuilt t)
restores-action t = R.realize (R.degree t) , cong (map-Maybe R.realize) (Native.load-save (R.degree t)) ,
  (λ F u → sym (Normal.normal-action t F u))

bytes-agree : (t u : R.Resident) → seal t ≡ seal u → R.SameAction t u
bytes-agree t u same = R.complete t u (just-inj _ _
  (sym (Native.load-save (R.degree t)) ∙ cong Native.load same ∙ Native.load-save (R.degree u)))

action-agrees : (t u : R.Resident) → R.SameAction t u → seal t ≡ seal u
action-agrees t u same = cong (λ p → Native.save (Circle.winding p)) (R.N.same-route {tt} {tt} t u same)

applies-both : (t : R.Resident) (z : ℤ) →
  (map-Maybe (λ d → inl (z + d)) (Native.load (seal t)) ≡ just (R.N.run {tt} {tt} t Clock.E.Grown (inl z))) ×
  (map-Maybe (λ d → inr (z - d)) (Native.load (seal t)) ≡ just (R.N.run {tt} {tt} t Clock.E.Grown (inr z)))
applies-both t z =
  (cong (map-Maybe (λ d → inl (z + d))) (Native.load-save (R.degree t)) ∙ cong just (sym (R.on-old t z))) ,
  (cong (map-Maybe (λ d → inr (z - d))) (Native.load-save (R.degree t)) ∙ cong just (sym (R.on-fresh t z)))

-- Growing a dial from fixed endpoints to an arbitrary selected point
-- changes the serialization problem. Based loops have canonical words.
-- A point of the circle cannot be decoded faithfully, even if a later
-- confirmation always closes the dialog at the same world.
module Based where
  module D = O.Dialog Circle.ΩS¹
  module A = Audit.At D.S
  open P.At D.S

  replies : (w : D.Stage) → Replies (D.ui w)
  now (replies D.dial) = loop-codec
  now (replies D.accept) = P.unit-codec
  more (replies D.dial) p = replies D.accept
  more (replies D.accept) _ = replies D.dial

  -- Each future edit can receive a newly authored winding; a prefix
  -- retains the individual loops, not merely their accumulated degree.
  history = compile (replies D.dial)
  replay = A.scan (replies D.dial)

module Moving where
  module D = O.Dialog Circle.S¹
  open P.At D.S
  impossible : Histories (D.ui D.dial) → ⊥
  impossible arch = 0≢1-ℤ (cong Circle.winding
    (necessary arch C.here Circle.base Circle.base refl Circle.loop))
