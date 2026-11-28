{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeNativeSliceCaptureCorrect where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma.Base using (_×_)
import PureLambdaSyntax as L
import PureLambdaStructure as St
open import PureLambdaDiscrete using (varIndex)
import GenerativeAnnotation as N
import GenerativeAnnotationTraversal as Tr
import GenerativeAnnotationMovement as MV
import GenerativeAnnotatedRequest as A
import GenerativeAnnotatedMap as Map
import GenerativeGroundSelectors as Q
import GenerativeGroundStore as Store
import GenerativeNativeClosureImage as High
import GenerativeNativeSliceCorrect as Small
import GenerativeNativeSliceCapture as Source
import GenerativeNativeSpecialization as Native
import GenerativeNativePlan as P

module At {im Δ decls args} (h : High.Capture im Δ decls args) (g : Q.Ground Δ) (ρ : Store.D.Env Δ) where
  module Load = Source.Load h
  module H = Load.H
  module C = Small.Compare H.target Load.written H.target-formed Load.receipt g ρ
  module Full = Native.Capture g H.valid (Map.terms H.map) H.fit H.source ρ

  private
    module O = A.Operands H.Src.operands
    actual : ∀ {a} (e : N.ExprCode _ a) →
      N.term (Tr.Move.expr Load.σ e) ≡ L.substT (Map.terms H.map) (N.term e)
    actual e = Tr.Erases.expr-erases Load.σ e ∙ St.subst-cong (MV.slots-erase H.map) (N.term e)

    under : ∀ {a} (e : N.ExprCode (_ L.▻ L.ticket) a) →
      N.term (Tr.Move.expr (Tr.lift Load.σ) e) ≡ L.substT (L.liftS (Map.terms H.map)) (N.term e)
    under e = Tr.Erases.expr-erases (Tr.lift Load.σ) e ∙
      St.subst-cong (λ v → Tr.lift-erases Load.σ v ∙ (λ i → L.liftS (λ x → MV.slots-erase H.map x i) v)) (N.term e)

    -- Moving all source annotations commutes with the ordinary capture
    -- lowerer's erasure and preserves the newborn reply at slot zero.
    same-selectors : Q.lower g C.I.original ≡ Q.lower g Full.closed
    same-selectors i = Q.slots (Q.key-slot g (actual O.key i)) (Q.ticket-slot g (actual O.permit i))
      (Q.key-slot (Q.ticketG g) (under O.destination i)) (Q.ticket-slot (Q.ticketG g) (under O.callback i))

    at-slots : Q.Slots Δ → P.Plan
    at-slots (Q.slots k w d c) = P.plan (ρ k) (ρ w) (Store.D.extend ρ 0 d) (P.mode (varIndex c) (Store.D.extend ρ 0 c))

  -- Both routes start with the same independently decoded higher-order
  -- shipment. Equality covers any future input to its staged callback.
  plan : C.New.resident ≡ Full.Run.resident
  plan = sym C.plan ∙ cong at-slots same-selectors

  key : P.Plan.key C.New.resident ≡ Store.D.eval (N.term O.key) Full.read-at
  key = cong P.Plan.key plan ∙ Full.key

  warrant : P.Plan.warrant C.New.resident ≡ Store.D.eval (N.term O.permit) Full.read-at
  warrant = cong P.Plan.warrant plan ∙ Full.warrant

  continuation : (a : ℕ) →
    (P.Plan.destination C.New.resident ≡ Store.D.eval (N.term O.destination) (Store.D.extend Full.read-at a)) ×
    (P.answer (P.Plan.action C.New.resident) a ≡ Store.D.eval (N.term O.callback) (Store.D.extend Full.read-at a))
  continuation a = (cong P.Plan.destination plan ∙ fst (Full.continuation a)) ,
    (cong (λ p → P.answer (P.Plan.action p) a) plan ∙ snd (Full.continuation a))

  -- The omitted authority concerns the receiving cut that actually
  -- runs these inlined closures. Fresh issued or callback warrants use
  -- the same numeric coordinates in either execution.
  module Authority = C.Authority
