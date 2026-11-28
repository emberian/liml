{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSliceRegraft where

open import Cubical.Foundations.Prelude
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeActions as E
import GenerativeAnnotation as N
import GenerativeAnnotationTraversal as Tr
import GenerativeAnnotationMovement as Move
import GenerativeAnnotationLaws as Law
import GenerativeAnnotatedRequest as Raw
import GenerativeAnnotatedScope as C
import GenerativeFreshAdmission as Fresh
import GenerativeMonicRegraft as Mono
import GenerativeRequestSlice as Slice
open import GenerativeSupportMask using (select; include)
open import GenerativeRenamingReflection using (Injective)

private variable Γ Δ Θ : L.Ctx

-- Restriction takes the actual annotated replacement for each selected
-- declaration. Unselected entries will never occur in the resulting code.
restrict : L.Ren Γ Δ → Tr.Sub Δ Θ → Tr.Sub Γ Θ
restrict r σ v = σ (r v)

fusion : (r : L.Ren Γ Δ) (σ : Tr.Sub Δ Θ) (p : Raw.Operands Γ) →
  Mono.Relocate.frame σ (Fresh.frame r p) ≡ Mono.Relocate.frame (restrict r σ) p
fusion r σ (Raw.frame k w d c) i = Raw.frame (before k i) (before w i) (after d i) (after c i)
  where
  τ = restrict r σ

  before : ∀ {a} (e : N.ExprCode _ a) → Tr.Move.expr σ (Tr.Ren.expr r e) ≡ Tr.Move.expr τ e
  before = Law.RenSub.expr {m = r} {n = σ} {o = τ} (λ _ → refl)

  after : ∀ {a} (e : N.ExprCode (_ L.▻ L.ticket) a) →
    Tr.Move.expr (Tr.lift σ) (Tr.Ren.expr (L.liftR r) e) ≡ Tr.Move.expr (Tr.lift τ) e
  after = Law.RenSub.expr {m = L.liftR r} {n = Tr.lift σ} {o = Tr.lift τ}
    (Law.RenSub.under {r = r} {σ} {τ} (λ _ → refl))

module Packet (s : C.ScopeCode Γ) (p : Raw.Operands Γ) (well : C.Well s)
  (U : G.Tel Δ) (W : G.Valid U) (σ : Tr.Sub Γ Δ) where
  module Cut = Slice.Compile s p using (mask; scope; shortened; operands; complete-source)
  module Check = Slice.Compile.At s p well using (keep; whole; grade)
  inc = include Cut.mask
  replacements = restrict inc σ
  T = C.scope Cut.scope
  target = Mono.Relocate.frame σ p

  same-program : Mono.Relocate.frame replacements Cut.operands ≡ target
  same-program = sym (fusion inc σ Cut.operands) ∙ cong (Mono.Relocate.frame σ) Cut.complete-source

  -- Ambient payment is sufficient, but unused declarations need neither
  -- paid replacements nor an injectivity certificate for this packet.
  restrict-fit : Move.Substitution.Fit σ (C.scope s) U → Move.Substitution.Fit replacements T U
  restrict-fit h v = fst w , E.eq-trans (snd w) (E.eq-path
    (cong (G.subTy (Tr.erase σ)) (Slice.Scope.reindexes Cut.shortened v) ∙ E.sub-ren inc (Tr.erase σ) (G.lookup T v)))
    where w = h (inc v)

  module Old = Raw.At (C.scope s) Check.whole p using (grade; receive)
  module New = Raw.At U W target using (grade; receive)
  module OnSupport (paid : Move.Substitution.Fit replacements T U) (mon : Mono.Sub.Monic replacements) where
    module Local = Mono.Relocate.Frame replacements mon T U Check.keep W paid Cut.operands using (same-obligation)

    same-obligation : Old.grade Old.receive ≡ New.grade New.receive
    same-obligation = sym Check.grade ∙ Local.same-obligation ∙
      cong (λ f → Raw.At.grade U W f (Raw.At.receive U W f)) same-program

  -- Even term-valued replacements on the selected slots can be recognized
  -- as an injection by evaluating their arity equations. No condition is
  -- imposed on the programs written for slots outside the closed mask.
  computed-injection : (paid : Move.Substitution.Fit replacements T U) (r : L.Ren (select Cut.mask) _)
    → Mono.Agrees replacements r → Injective r → Old.grade Old.receive ≡ New.grade New.receive
  computed-injection paid r q inj = OnSupport.same-obligation paid (Mono.computes-renaming replacements r q inj)
