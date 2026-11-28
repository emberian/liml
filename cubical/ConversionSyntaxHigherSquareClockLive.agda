{-# OPTIONS --safe --cubical --guardedness #-}
module ConversionSyntaxHigherSquareClockLive where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int using (ℤ)
open import Cubical.Data.Unit.Base using (Unit; tt*)
import Cubical.HITs.S1.Base as Circle
import ConversionSyntaxHigherAdequacy
import ConversionSyntaxHigherCertificateClock as Clock
import ConversionSyntaxHigherSquarePath

open Clock using (module H; module T; Frame; Job; redex; direct; use)
private
  module A = ConversionSyntaxHigherAdequacy.Over.At Unit (λ _ _ → Unit) Clock.clock using (Live; meaning)
  module Direct = ConversionSyntaxHigherAdequacy.Over.At.Direct Unit (λ _ _ → Unit) Clock.clock using (eval; invariant)

  env : H.I.Env A.Live Frame
  env = tt* , λ f → f

  observe : H.I.Val A.Live Job → Circle.S¹
  observe f = Clock.port {Circle.base} (f tt*)

  point : (q : Circle.S¹) → observe (Direct.eval (use q) env) ≡ q
  point Circle.base = refl
  point (Circle.loop i) = refl

  module Cal = ConversionSyntaxHigherSquarePath.For.Model.Section H.Base H.Op A.Live A.meaning
    {Γ = Frame} {A = Job} Circle.S¹ Circle.S¹ env use observe (λ x → x) point using (itinerary; read-itinerary)

-- Reduce the open identity application, then move the quoted resident
-- through k signed turns. Reading the live result recovers the path.
routed : ℤ → redex T.≈ direct
routed k = Cal.itinerary {x = Circle.base} {y = Circle.base} (Circle.intLoop k)

live-trace : (k : ℤ) → (λ i → observe (Direct.invariant (routed k) env i)) ≡ Circle.intLoop k
live-trace k = Cal.read-itinerary {x = Circle.base} {y = Circle.base} (Circle.intLoop k)
