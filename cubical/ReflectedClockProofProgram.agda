{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedClockProofProgram where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Data.Int.Base using (ℤ; _·_)
open import Cubical.HITs.S1.Base as C using (S¹; base)
import ClockProofTransformer as P
import CircleAutomorphismSheets as K
import ReflectedGuardedClockQuestion as Q
import ReflectedRequestClockSheetSource as S
import ReflectedRequestClockSheets as W
import ReflectedFaceRegraft as F
import RequestClockSheets as R

private
  Γ = Q.I.L.empty
  query = Q.question Γ
  base-route = S.Source.border base
  Route = S.Source.s ≡ S.Source.t
  Raw = Q.Q.Answer query

-- The vat reprograms a closed route comparison obtained from the
-- second demand of an actual upper resident. The caller supplies any
-- admissible proof. Its annotated statement fixes the boundary.
Offered = Q.I.R.Read (Q.Q.wanted query)

received : Offered → Raw
received a = invEq (Q.Q.wire query) (Q.I.R.M.result Q.Ask.worker Q.Ask.origin (Γ , a , tt*))

private
  proof : Raw → S.Written
  proof = Q.Q.At.write query 2 (Q.Q.rim query)

transform : P.Program → Offered → S.Written
transform f a = proof (P.run f (received a))

private
  lower-route : Route → Q.I.L.Tm Γ S.Source.RouteType
  lower-route u = S.Decl.I.internal {Γ} {S.Source.Name} {S.Source.s} {S.Source.t} u

  value : Route → S¹ ≡ S¹
  value p = S.M.val (lower-route p) tt*

  origin = S.route-line base

  to-clock : Raw → K.clock ≡ K.clock
  to-clock h = fst S.unseal (S.M.val (proof h) tt*)

  raw-line : (h : Raw) → to-clock h ≡ subst (λ x → x ≡ x) origin (cong value h)
  raw-line h = cong (fst S.unseal) (S.Installed.Read.exact
    {Γ} {S.Source.RouteType} {lower-route base-route} {lower-route base-route} (cong lower-route h) tt*)

  acts : (f : P.Program) (h : Raw) → to-clock (P.run f h) ≡ P.run f (to-clock h)
  acts f h = raw-line (P.run f h)
    ∙ cong (subst (λ x → x ≡ x) origin) (P.natural value f h)
    ∙ P.rebase origin f (cong value h)
    ∙ cong (P.run f) (sym (raw-line h))

  turns : (f : P.Program) (n : ℤ) → P.run f (K.write n) ≡ K.write (P.degree f · n)
  turns f n = sym (P.natural rotate f (C.intLoop n))
    ∙ cong (cong rotate) (sym (C.decodeEncode base (P.run f (C.intLoop n)))
      ∙ cong C.intLoop (P.scale f (C.intLoop n) ∙ cong (P.degree f ·_) (C.windingℤLoop n)))
    where rotate = λ z → ua (K.rotate z)

  bill : (f : P.Program) (h : Raw) →
    fst S.classify (S.M.val (proof (P.run f h)) tt*) ≡ P.degree f · fst K.classify (to-clock h)
  bill f h = cong (fst K.classify) (acts f h
    ∙ cong (P.run f) (sym (K.complete (to-clock h))) ∙ turns f (fst K.classify (to-clock h)))
    ∙ K.count (P.degree f · fst K.classify (to-clock h))

original : Offered → ℤ
original a = fst K.classify (to-clock (received a))

replay : (f : P.Program) (a : Offered) →
  R.read-delivery (W.install (S.M.val (transform f a) tt*)) ≡ P.degree f · original a
replay f a = W.observe (transform f a) ∙ bill f (received a)

repair : (f : P.Program) (a : Offered) → fst F.measure (F.install (transform f a)) ≡ P.degree f · original a
repair f a = secEq F.measure (fst S.classify (S.M.val (transform f a) tt*)) ∙ bill f (received a)
  where open import Cubical.Foundations.Equiv using (secEq)

normalized : (f : P.Program) (a : Offered) →
  fst S.classify (S.M.val (transform f a) tt*) ≡ P.score f · original a
normalized f a = bill f (received a) ∙ cong (_· original a) (P.computes f)

source : ℤ → Offered
source n = fst (Q.Q.wire query) (Q.answer Γ n)

source-value : (n : ℤ) → original (source n) ≡ n
source-value n = cong (λ t → fst S.classify (S.M.val t tt*)) (Q.same-source n) ∙ S.count n
