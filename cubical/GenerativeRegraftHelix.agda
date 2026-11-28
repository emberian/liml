{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRegraftHelix where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Int using (ℤ; pos; negsuc; _+_; posNotnegsuc)
open import Cubical.HITs.S1.Base using (S¹; base; helix; winding; intLoop; windingℤLoop; winding-hom)
import GenerativeRegraftUniversality
import GenerativeRegraftObservation

private module V = GenerativeRegraftUniversality.Family S¹ using (Merges; represents)
module World = GenerativeRegraftObservation.Captures S¹ base using (constant; module P; module Resident)
module Dial = World.Resident helix (pos 0) using (resume; returns)

-- A fixed pair admits integer-many regrafts. We choose the actual one
-- reached by each remote answer and read the resulting continuation.
run : ℤ → V.Merges base base
run n = invEq (V.represents base base) (intLoop n)

observed : (p : base ≡ base) → ℤ
observed p = World.P.value (Dial.resume base) (p , tt*)

shows : (n : ℤ) → observed (intLoop n) ≡ n
shows n = Dial.returns base (intLoop n) ∙ windingℤLoop n

compose : (p q : base ≡ base) → observed (p ∙ q) ≡ observed p + observed q
compose p q = Dial.returns base (p ∙ q) ∙ winding-hom p q
  ∙ sym (cong₂ _+_ (Dial.returns base p) (Dial.returns base q))

-- A constant-output observer defined for all eastern arrivals cannot
-- reproduce even the 0 and -1 outcomes of this based dial. The dial
-- works because its result is helix y at the *actual* arrival y.
no-flat-extension :
  (plain : (y : S¹) → V.Merges base y → ℤ) →
  ((n : ℤ) → plain base (run n) ≡ observed (intLoop n)) → ⊥
no-flat-extension plain eq = posNotnegsuc 0 0
  (sym (eq (pos 0) ∙ shows (pos 0))
    ∙ World.constant plain (run (pos 0)) (run (negsuc 0))
    ∙ eq (negsuc 0) ∙ shows (negsuc 0))
