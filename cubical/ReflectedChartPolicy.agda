{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedChartPolicy where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Data.Int.Base using (ℤ; pos; _·_)
open import Cubical.Data.Int.Properties using (·IdR; injPos)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Nat.Properties using (snotz; injSuc)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (tt*)
import CircleChartPolicy as Chart
import ClockProofTransformer as Uniform
import ReflectedRequestClockSheetSource as S
import ReflectedClockProofProgram as T
import CompiledClockProgramRegraft as C
import CertifiedClockProgramRequest as M
import ReflectedFaceRegraft as F

-- Here an editor is authorized to read the measured coordinate of this
-- particular circle. Any pointed change of chart can still intervene.
-- Precision of the retained environment changes the operations a vat
-- can define even when the same higher proof is used for its input.
module At (p : Chart.Policies) where
  program : M.Receipt → S.Written
  program r = S.emit (fst p (M.Receipt.winding r))

  repair : M.Receipt → F.Regrafts
  repair r = F.install (program r)

  result : (r : M.Receipt) → fst F.measure (repair r) ≡ fst p (T.original (M.Receipt.offered r))
  result r = F.installed-count (fst p (M.Receipt.winding r)) ∙ sym (cong (fst p) (M.Receipt.at-cut r))

  -- Move the entire relative extension along the chart change (its
  -- winding includes the old-cut identification, not only the new family).
  rechart : Chart.Chart → F.Regrafts → F.Regrafts
  rechart e r = invEq F.measure (Chart.induced e (fst F.measure r))

  coherent : (e : Chart.Chart) (r s : M.Receipt) →
    M.Receipt.winding s ≡ Chart.induced e (M.Receipt.winding r) → repair s ≡ rechart e (repair r)
  coherent e r s align = invEq (congEquiv {x = repair s} {y = rechart e (repair r)} F.measure)
    (F.installed-count (fst p (M.Receipt.winding s)) ∙ cong (fst p) align ∙ snd p e (M.Receipt.winding r)
      ∙ sym (cong (Chart.induced e) (F.installed-count (fst p (M.Receipt.winding r))))
      ∙ sym (secEq F.measure (Chart.induced e (fst F.measure (repair r)))))

-- Saturation keeps the direction of an arbitrarily large movement but
-- spends a single turn of the clock. It commutes with every pointed
-- chart equivalence. It cannot be supplied by a uniform loop editor.
clip : ℤ → ℤ
clip = Chart.install (λ _ → pos 1)

saturating : Chart.Policies
saturating = clip , Chart.covariant clip (Chart.symmetry (λ _ → pos 1))

module Saturate = At saturating

no-uniform-editor : (f : Uniform.Program) →
  ((r : M.Receipt) → C.execute f (M.Receipt.winding r) ≡ fst F.measure (Saturate.repair r)) → ⊥
no-uniform-editor f eq = snotz (injSuc (injPos impossible))
  where
  one : Uniform.score f ≡ pos 1
  one = sym (·IdR (Uniform.score f)) ∙ eq (M.named (pos 1)) ∙ F.installed-count (pos 1)
  impossible : pos 2 ≡ pos 1
  impossible = sym (cong (_· pos 2) one) ∙ eq (M.named (pos 2)) ∙ F.installed-count (pos 1)
