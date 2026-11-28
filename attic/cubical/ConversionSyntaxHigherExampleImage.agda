{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherExampleImage where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (tt*)
import ConversionSyntaxHigherExampleDomain as D
import ConversionSyntaxOperandsCapture as Operand

module Vm = Operand.Over.At D.Atom D.Edge ℓ-zero D.ground
module P = Vm.P
module H = Vm.H

-- One answer has arrived on the expanded ship. The saved source image
-- contains its actual register row, including that particular ticket.
prefix : H.Trace 1 D.new-program
prefix = D.fresh , tt*

module Saved = Vm.Source D.resident D.new-row 1 prefix
resumed : P.Program D.Ticket D.new-cut
resumed = Vm.resume Saved.image

private
  remainder : P.Program D.Ticket D.new-cut
  remainder = snd (H.after 1 D.new-program prefix)
  terminal : P.Play remainder
  terminal = tt*
  restore-path : remainder ≡ resumed
  restore-path = sym Saved.at-original-cut
  arrived : D.Ticket D.new-cut → Σ D.World D.Ticket
  arrived v = D.new-cut , v

run-image : P.Play resumed
run-image = subst P.Play restore-path terminal

actual-output : Σ D.World D.Ticket
actual-output = H.readAt resumed run-image

captured-fresh : actual-output ≡ (D.new-cut , D.fresh)
captured-fresh =
  sym (λ i → H.readAt (restore-path i) (subst-filler P.Play restore-path terminal i))
  ∙ cong arrived D.fresh-output

-- Even after mapping every old output to the new cut, no run executed
-- at the legacy recipient can realize this image's cut and answer.
no-legacy-realization : (ρ : P.Play D.old-program) →
  (D.new-cut , D.old-result→new (P.value D.old-program ρ)) ≡ actual-output → ⊥
no-legacy-realization ρ same = false≢true (cong (λ p → D.classify-tag (fst p) (snd p)) (same ∙ captured-fresh))
