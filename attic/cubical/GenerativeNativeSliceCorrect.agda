{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeNativeSliceCorrect where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; idEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.Empty.Base using (rec)
open import Cubical.Data.Nat using (ℕ; znots)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (≃-×)
import PureLambdaSyntax as L
import GenerativeAnnotation as N
import GenerativeAnnotationRenaming as R
import GenerativeAnnotationTraversal as Tr
import GenerativeAnnotatedRequest as A
import GenerativeAnnotatedScope as C
import GenerativeSupportClosure as Cl
import GenerativeGroundSelectors as Q
import GenerativeGroundStore as St
import GenerativeNativeCut as Cut
import GenerativeNativePlan as P
import GenerativeSliceEvidence as Evidence
import GenerativeNativeSliceImage as Native

private
  module D = St.D

  evaluate : ∀ {Γ Δ a} (r : L.Ren Γ Δ) (e : N.ExprCode Γ a) (f : N.ExprCode Δ a) →
    Tr.Ren.expr r e ≡ f → (δ : D.Env Δ) →
    D.eval (N.term f) δ ≡ D.eval (N.term e) (D.renEnv r δ)
  evaluate r e f p δ = cong (λ z → D.eval z δ) (cong N.term (sym p) ∙ R.expr r e) ∙
    D.rename-eval r (N.term e) δ

  under : ∀ {Γ Δ a} (r : L.Ren Γ Δ) (e : N.ExprCode (Γ L.▻ L.ticket) a)
    (f : N.ExprCode (Δ L.▻ L.ticket) a) → Tr.Ren.expr (L.liftR r) e ≡ f →
    (δ : D.Env Δ) (a : ℕ) → D.eval (N.term f) (D.extend δ a) ≡ D.eval (N.term e) (D.extend (D.renEnv r δ) a)
  under r e f p δ a = evaluate (L.liftR r) e f p (D.extend δ a) ∙
    cong (D.eval (N.term e)) (λ i v → D.ren-extend r δ a v i)

  -- Zero and one suffice to distinguish returning a future input from
  -- returning a captured constant. This tests the action as a function.
  action-ext : (a b : P.Action) → ((x : ℕ) → P.answer a x ≡ P.answer b x) → a ≡ b
  action-ext P.incoming P.incoming h = refl
  action-ext P.incoming (P.captured _) h = rec (znots (h 0 ∙ sym (h 1)))
  action-ext (P.captured _) P.incoming h = rec (znots (sym (h 0) ∙ h 1))
  action-ext (P.captured _) (P.captured _) h = cong P.captured (h 0)

module Compare {Γ} (s : C.ScopeCode Γ) (d : A.Operands Γ) (well : C.Well s)
  (r : A.At.Receipt (C.scope s) (C.valid s well) d) (g : Q.Ground Γ) (ρ : D.Env Γ) where
  module I = Native.Image s d well r g ρ
  module Old = P.Closed g I.At.whole I.original ρ
  module New = P.Closed I.kept I.At.keep I.request I.projected
  private
    open A.Operands
    ref = I.Job.complete-source
    v = I.Job.operands

    by-key = evaluate I.ren (key v) (key d) (cong key ref) ρ
    by-permit = evaluate I.ren (permit v) (permit d) (cong permit ref) ρ
    by-dest = under I.ren (destination v) (destination d) (cong destination ref) ρ
    by-callback = under I.ren (callback v) (callback d) (cong callback ref) ρ

  -- Although lexical slot numbers and permanent local row identifiers
  -- may change, the two compiled runtime plans are equal as data.
  plan : Old.resident ≡ New.resident
  plan i = P.plan
    ((Old.key-correct ∙ by-key ∙ sym New.key-correct) i)
    ((Old.warrant-correct ∙ by-permit ∙ sym New.warrant-correct) i)
    ((fst (Old.continuation-correct 0) ∙ by-dest 0 ∙ sym (fst (New.continuation-correct 0))) i)
    (action-ext (P.Plan.action Old.resident) (P.Plan.action New.resident)
      (λ x → snd (Old.continuation-correct x) ∙ by-callback x ∙ sym (snd (New.continuation-correct x))) i)

  module Authority (E : Cut.Fact → Type) (home : Bool) where
    private
      module At = Cut.Cut E home
      module Slots = Evidence.Model ℕ ℕ (λ k t → E (At.src , k , t))
    Omitted = Slots.Hidden s I.Job.mask ρ

    -- Holds for any later service. Retaining a plan therefore preserves
    -- its behavior even when a previously authorized full cut ceases to
    -- exist. Reconstructing that full cut still demands every omitted row.
    payments : At.Paid I.store ≃ (At.Paid I.visible × Omitted)
    payments = pathToEquiv (sym (At.layout-due g (C.scope s) ρ)) ∙ₑ
      Slots.split s I.Job.mask (Cl.closed s _) ρ ∙ₑ
      ≃-× (pathToEquiv (At.layout-due I.kept (C.scope I.Job.scope) I.projected)) (idEquiv _)
