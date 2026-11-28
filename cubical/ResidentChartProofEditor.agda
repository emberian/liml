{-# OPTIONS --cubical --safe --guardedness #-}
module ResidentChartProofEditor where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc)
import ResidentProtocol as V
import ClockProofTransformer as U
import ChartProofTransformer as E
import CircleChartPolicy as Chart
import ReflectedChartPolicy as Policy
import CertifiedClockProgramRequest as M
import ReflectedClockProofProgram as T
import ReflectedRequestClockSheetSource as S
import ReflectedRequestClockSheets as W
import ReflectedFaceRegraft as F
import ReflectedClockCoalescence as C
import RequestClockSheets as R
import RequestClockSheetGrowth as G

-- The first peer supplies executable source, a second independently
-- supplies a higher judgment, and the measurement must prove its
-- statement about the particular judgment that just arrived.
data Cut : Type where
  start : Cut
  armed : E.Program → Cut
  observed : E.Program → T.Offered → Cut
  settled : E.Program → M.Receipt → Cut

data Command : Cut → Type where
  editor : Command start
  comparison : ∀ {f} → Command (armed f)
  measurement : ∀ {f a} → Command (observed f a)

Answer : (x : Cut) → Command x → Type
Answer _ editor = E.Program
Answer _ comparison = T.Offered
Answer (observed _ a) measurement = Σ[ n ∈ ℤ ] T.original a ≡ n

next : (x : Cut) (o : Command x) → Answer x o → Cut
next _ editor f = armed f
next (armed f) comparison a = observed f a
next (observed f a) measurement (n , h) = settled f (M.measured a n h)

signature : V.Signature ℓ-zero ℓ-zero ℓ-zero
signature = record { World = Cut ; Command = Command ; Answer = Answer ; next = next }

module Vat = V.Protocol signature

Result : Cut → Type
Result (settled f r) = S.Written
Result _ = Unit

live : Vat.Program Result start
live = Vat.call editor λ f → Vat.call comparison λ a → Vat.call measurement λ where
  (n , h) → Vat.ret (Policy.At.program (E.policy f) (M.measured a n h))

play : E.Program → M.Receipt → Vat.Play live
play f (M.measured a n h) = f , a , (n , h) , tt*

sheet : E.Program → M.Receipt → S.Written
sheet f r = Vat.value live (play f r)

-- The lower callback consumes the received higher proof at any
-- receiving context, including a receiving cut distinct from its source.
resume : ∀ {Δ} → E.Program → M.Receipt → S.L.Tm Δ (S.L.pull S.SheetType S.L.terminal)
resume f r = S.L.splice (S.L.box S.L.empty (sheet f r)) S.L.terminal

callback : ∀ {Δ} (δ : S.M.Env Δ) (f : E.Program) (r : M.Receipt) →
  R.read-delivery (W.install (S.M.val (resume {Δ} f r) δ)) ≡ E.eval f (M.Receipt.winding r)
callback {Δ} δ f r = W.returns {Δ} δ (E.eval f (M.Receipt.winding r))

genuine : ∀ {Δ} (δ : S.M.Env Δ) (f : E.Program) (r : M.Receipt) →
  R.read-delivery (W.install (S.M.val (resume {Δ} f r) δ)) ≡ E.eval f (T.original (M.Receipt.offered r))
genuine {Δ} δ f r = callback {Δ} δ f r ∙ sym (cong (E.eval f) (M.Receipt.at-cut r))

repair : E.Program → M.Receipt → F.Regrafts
repair f r = F.install (sheet f r)

-- Both the historical family and the old-cut identification move with
-- a regraft. Two actual plays can report different oriented windings.
rechart : (e : Chart.Chart) (f : E.Program) (r s : M.Receipt) →
  M.Receipt.winding s ≡ Chart.induced e (M.Receipt.winding r) →
  repair f s ≡ Policy.At.rechart (E.policy f) e (repair f r)
rechart e f = Policy.At.coherent (E.policy f) e

-- Coalescing two deliveries asks about either an entire higher
-- continuation at the merged cut, or its projection after reply growth.
module Merge (f g : E.Program) (r s : M.Receipt) where
  left = E.eval f (M.Receipt.winding r)
  right = E.eval g (M.Receipt.winding s)
  a = sheet f r
  b = sheet g s

  full : left ≡ right → C.Merge.Regrafts a b
  full h = C.Merge.restore a b (S.count left ∙ h ∙ sym (S.count right))

  requires : C.Merge.Regrafts a b → left ≡ right
  requires w = sym (S.count left) ∙ C.Merge.needed a b w ∙ S.count right

  project : G.odd left ≡ G.odd right → C.projected a ≡ C.projected b
  project h = C.Visible.merge a b (cong G.odd (S.count left) ∙ h ∙ sym (cong G.odd (S.count right)))

  project-requires : C.projected a ≡ C.projected b → G.odd left ≡ G.odd right
  project-requires w = sym (cong G.odd (S.count left)) ∙ C.Visible.needed a b w ∙ cong G.odd (S.count right)

-- A remote composition first doubles the actual incoming measurement.
-- A subsequent guard inspects its output, paying seven turns specifically
-- at magnitude two and saturating to one turn elsewhere.
distinguish : E.Program
distinguish = E.compose (E.linear (U.then U.incoming U.incoming))
  (E.at 2 (E.set (pos 7)) (E.set (pos 1)))

first-reversed : E.eval distinguish (negsuc 0) ≡ negsuc 6
first-reversed = refl

second-forward : E.eval distinguish (pos 2) ≡ pos 1
second-forward = refl
