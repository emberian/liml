{-# OPTIONS --cubical --safe --guardedness #-}
module ResidentClockReconstruction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; invEq; _∙ₑ_; propBiimpl→Equiv)
open import Cubical.Data.Int using (pos; isSetℤ; discreteℤ)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import Cubical.HITs.S1 as Circle
import ClockRelationSection as C
import ResidentClockRelation
import ReflectedWindingClassification as W

-- Fix the whole old pointed program. Its recorded clock is the route
-- observed by interpreting that term, including a receipt at its cut.
private
  module Free = C.NewEquation (λ _ → Circle.S¹) (λ _ → Circle.isGroupoidS¹)
  module Rel = C.Pointed Circle.isGroupoidS¹ Circle.base

module Source (t : W.Resident) where
  module A = ResidentClockRelation.Action t

  archived = Free.record-tick A.route
  Repair = fiber Free.restrict archived

  -- A repair consists of a pointed program on the quotient and a
  -- pointed homotopy identifying its restriction with this very archive.
  square : Repair ≃ (A.route ∙ A.route ≡ refl)
  square = Free.residual-for-tick A.route ∙ₑ Rel.relation A.route

  degree : Repair ≃ (W.degree t ≡ pos 0)
  degree = square ∙ₑ propBiimpl→Equiv (Circle.isSetΩS¹ _ _) (isSetℤ _ _)
    (λ guard → A.implies-zero (A.implements-square guard)) A.zero-fills

  reconstruct : Dec Repair
  reconstruct with discreteℤ (W.degree t) (pos 0)
  ... | yes paid = yes (invEq degree paid)
  ... | no apart = no (λ proposed → apart (fst degree proposed))

  -- The homotopy seen by *any* open protocol continuation is extracted
  -- from the extension's actual restriction receipt. Resume.With in
  -- ResidentClockRelation transports subsequent plays and their results.
  run : Repair → A.Twice
  run e = A.implements-square (fst square e)
