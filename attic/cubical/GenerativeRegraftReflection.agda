{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRegraftReflection where

open import Cubical.Foundations.Prelude
import GenerativeTelescope as G
import GenerativeAnnotationTraversal as Tr
import GenerativeAnnotationMovement as M
import GenerativeAnnotatedRequest as A
import GenerativeAnnotatedRegraft as R
import GenerativeGateReflection as Trace
import GenerativeRequestSource as Source

-- The maps need only retract these four complete source trees. Other
-- slots may grow, collapse or remain unavailable at the original cut.
module At {Γ Δ} (T : G.Tel Γ) (U : G.Tel Δ) (v : G.Valid T) (w : G.Valid U)
  (σ : Tr.Sub Γ Δ) (out : M.Substitution.Fit σ T U)
  (τ : Tr.Sub Δ Γ) (back : M.Substitution.Fit τ U T)
  (d : A.Operands Γ) (returns : R.move τ (R.move σ d) ≡ d) where

  module Send = R.Recheck T U v w σ out d
  module Undo = R.Recheck U T w v τ back (R.move σ d)
  module Old = Send.Before
  module New = Send.After

  reflect : New.Receipt → Old.Receipt
  reflect r = subst (A.At.Receipt T v) returns (Undo.licensed r)

  private
    module RD = Trace.For Old.KeyOK Old.WarrantOK Old.DestinationOK Old.CallbackOK (Source.Request T) Old.request-at
    module RU = Trace.For New.KeyOK New.WarrantOK New.DestinationOK New.CallbackOK (Source.Request U) New.request-at

    correspondence : Trace.Backs RD.Conditions RU.Conditions
    correspondence = Trace.both Send.key-ok (λ p → subst (A.At.KeyOK T v) returns (Undo.key-ok p)) (
      Trace.both Send.permit-ok (λ p → subst (A.At.WarrantOK T v) returns (Undo.permit-ok p)) (
      Trace.both Send.destination-ok (λ p → subst (A.At.DestinationOK T v) returns (Undo.destination-ok p)) (
      Trace.both Send.callback-ok (λ p → subst (A.At.CallbackOK T v) returns (Undo.callback-ok p)) Trace.nil)))

  -- Stronger than agreement on ready/reject. A parked request whose
  -- warrant survives but whose callback fails still fails at that callback.
  detects-same-obligation : Old.grade Old.receive ≡ New.grade New.receive
  detects-same-obligation = Trace.same {s = Old.grade Old.receive} {t = New.grade New.receive}
    correspondence (RD.read Old.receive) (RU.read New.receive)
