{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeObservationGrantGrowth where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; true; not; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (Unit; Unit*; tt; tt*)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import GenerativeTelescope as T
import GenerativeObservationSource as S
import GenerativeObservationPermission as Growth
import GenerativeObservationRouting as Image

open Image using (Method; read-bit; Answer; frame; ρ; origin; request; incoming; onward; back; cut)
module M = Image.M using (Paid; module Installed)

-- An original grant reads the bit as issued. The arriving grant exposes
-- a different meaning on this receiver. Separate grants can disagree
-- because the vat has not supplied any way of identifying them.
permissions : Bool → Growth.Chart ℓ-zero
Growth.Chart.Old (permissions b) = Unit
Growth.Chart.Fresh (permissions b) = Unit
Growth.Chart.Seam (permissions b) = ⊥
Growth.Chart.left (permissions b) ()
Growth.Chart.right (permissions b) ()
Growth.Chart.before (permissions b) _ = b
Growth.Chart.added (permissions b) _ = not b
Growth.Chart.agrees (permissions b) ()

installed : Bool → Method → M.Paid → Growth.Chart ℓ-zero
installed c a (false , t , h) = permissions h
installed c a (true , t , h) = permissions false

module VM = M.Installed (Growth.install Method Bool Unit (λ k _ → Answer k) installed) using (module P; start; route)

live = VM.start frame ρ origin false

-- The saved frame, lexical world, request answer (including its actual
-- warrant) and method address coincide. Only the new grant varies.
saved fresh : VM.P.Play live
saved = (tt , false) , inl tt , tt*
fresh = (tt , false) , inr tt , tt*

old-value : VM.P.value live saved ≡ (false , tt , false)
old-value = refl

fresh-value : VM.P.value live fresh ≡ (true , tt , tt)
fresh-value = refl

pending = VM.route (S.inspect read-bit incoming (S.send onward) (S.send back)) (Image.D.extend ρ tt)
  (Image.W.extendW {s = cut} {A = T.reply (S.Operand.key request)} origin false) false

-- All tails below the single old grant satisfy the original universal
-- obligation. The added authorization admits a complete counterexample
-- even at this same pinned incoming warrant.
saved-safety : (grant : Unit) (tail : Unit*) → fst (VM.P.value pending (inl grant , tail)) ≡ false
saved-safety tt tt* = refl

no-extension : ((r : VM.P.Play pending) → fst (VM.P.value pending r) ≡ false) → ⊥
no-extension safe = false≢true (sym (safe (inr tt , tt*)))
