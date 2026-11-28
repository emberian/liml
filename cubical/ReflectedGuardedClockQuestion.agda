{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedGuardedClockQuestion where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.HITs.S1.Base as C using (S¹; base)
open import Cubical.Data.Int.Base using (ℤ)
import ReflectedGlobularInquiry
import ReflectedRequestClockSheetSource as S
import ReflectedRequestClockSheets as W
import ReflectedFaceRegraft as F
import RequestClockSheets as R

module I = ReflectedGlobularInquiry.For Unit (λ _ _ → S¹)
module Q = I.Question
private
  module A = S.Decl.At

-- The incoming context determines the actual lower terms mentioned in
-- the next request. At each such context, ask for a comparison of the
-- designated circle edge with itself, two dimensions above a key.
question : (Γ : I.L.Con) → I.Question Γ
question Γ .Q.family = A.Name Γ tt tt
question Γ .Q.depth = 2
question Γ .Q.rim = (tt* , A.s Γ tt tt , A.t Γ tt tt)
                   , A.border Γ tt tt base , A.border Γ tt tt base

module Ask = I.Ask question

answer : (Γ : I.L.Con) → ℤ → Q.Answer (question Γ)
answer Γ n = cong (A.border Γ tt tt) (C.intLoop n)

conversation : ℤ → Ask.Runs
conversation n = Ask.send (I.L.empty , answer I.L.empty n)

written : ℤ → S.Written
written n = Ask.consume (conversation n)

same-source : (n : ℤ) → written n ≡ S.emit n
same-source n = cong (Q.At.write (question I.L.empty) 2 (Q.rim (question I.L.empty)))
  (retEq (Q.wire (question I.L.empty)) (answer I.L.empty n))

-- Quoting the received proof and reopening it at arbitrary Δ drives
-- an actual higher transport of the receiving vat's suspended callback.
resume : ∀ {Δ} → ℤ → I.L.Tm Δ (I.L.pull S.SheetType I.L.terminal)
resume n = I.L.splice (I.L.box I.L.empty (written n)) I.L.terminal

callback : ∀ {Δ} (δ : S.M.Env Δ) (n : ℤ) →
  R.read-delivery (W.install (S.M.val (resume {Δ} n) δ)) ≡ n
callback {Δ} δ n = cong (λ t → R.read-delivery (W.install (S.M.val t tt*))) (same-source n)
  ∙ W.returns {I.L.empty} tt* n

repair : (n : ℤ) → fst F.measure (F.install (written n)) ≡ n
repair n = cong (λ t → fst F.measure (F.install t)) (same-source n) ∙ F.installed-count n
