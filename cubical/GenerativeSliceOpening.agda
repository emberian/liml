{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSliceOpening where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty.Base using (⊥)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeAnnotation as N
import GenerativeAnnotationTraversal as Tr
import GenerativeAnnotationMovement as Move
import GenerativeAnnotatedScope as C
import GenerativeAnnotatedRequest as Raw
import GenerativeWirePacket as Wire
import GenerativeRequestSlice as Slice
import GenerativeSliceRegraft as Regraft
import GenerativeFreshAdmission as Fresh
import GenerativeMonicRegraft as Mono
import GenerativeComputedSlots as Slots
open import GenerativeSupportMask using (select; injective)

private variable Γ Δ : L.Ctx

module Packet (s : C.ScopeCode Γ) (p : Raw.Operands Γ) (well : C.Well s)
  (U : G.Tel Δ) (W : G.Valid U) (σ : Tr.Sub Γ Δ) where
  module P = Regraft.Packet s p well U W σ
    using (module Cut; module Check; inc; replacements; T; target; same-program; module Old; module New; module OnSupport)
  module Origin = Wire.At (C.scope s) P.Check.whole (Wire.emit p) using (Opening; opened)
  module Arrival = Wire.At U W (Wire.emit P.target) using (Opening; opened)

  module Paid (fit : Move.Substitution.Fit P.replacements P.T U) where
    module Certified (mon : Mono.Sub.Monic P.replacements) where
      private
        module Cull = Fresh.Frame P.T (C.scope s) P.Check.keep P.Check.whole P.inc
          (injective P.Cut.mask) (Slice.Scope.reindexes P.Cut.shortened) P.Cut.operands using (ahead; behind)
        module R = Mono.Relocate.Frame P.replacements mon P.T U P.Check.keep W fit P.Cut.operands using (ahead; behind)

      -- Reconstruct all four typed operands through the exact wire images.
      -- The local source cut can differ from either public endpoint.
      transmit : Origin.Opening → Arrival.Opening
      transmit o = Arrival.opened P.target refl (subst (Raw.At.Receipt U W) P.same-program
        (R.ahead (Cull.behind (subst (Raw.At.Receipt (C.scope s) P.Check.whole)
          (Wire.unique (Origin.Opening.exact o) ∙ sym P.Cut.complete-source) (Origin.Opening.receipt o)))))

      recover : Arrival.Opening → Origin.Opening
      recover o = Origin.opened p refl (subst (Raw.At.Receipt (C.scope s) P.Check.whole) P.Cut.complete-source
        (Cull.ahead (R.behind (subst (Raw.At.Receipt U W)
          (Wire.unique (Arrival.Opening.exact o) ∙ sym P.same-program) (Arrival.Opening.receipt o)))))

      same-obligation = P.OnSupport.same-obligation fit mon

    -- A collision in these coordinates refutes monicity on the slice. It
    -- alone does not refute this particular call. A computed non-slot may
    -- still have a different monicity proof usable by Certified above.
    data Finding : Type where
      certified : (Origin.Opening → Arrival.Opening) → (Arrival.Opening → Origin.Opening) →
        P.Old.grade P.Old.receive ≡ P.New.grade P.New.receive → Finding
      alias : ∀ {a} (v w : L.Var (select P.Cut.mask) a) → (v ≡ w → ⊥) →
        N.term (P.replacements v) L.≈ N.term (P.replacements w) → (Mono.Sub.Monic P.replacements → ⊥) → Finding
      expression : ∀ {a} (v : L.Var (select P.Cut.mask) a) → (Slots.Slot (N.term (P.replacements v)) → ⊥) → Finding

    inspect : Finding
    inspect with Slots.inspect P.replacements
    ... | Slots.preserves _ _ _ mon = certified (Certified.transmit mon) (Certified.recover mon) (Certified.same-obligation mon)
    ... | Slots.aliases v w diff equal fails = alias v w diff equal fails
    ... | Slots.computation v unrepresented = expression v unrepresented
