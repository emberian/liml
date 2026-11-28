{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeTraceBranch where

open import Cubical.Foundations.Prelude
import PureLambdaNormal as L
import GenerativeTelescope as G
import GenerativeAnnotation as N
import GenerativeKeyTrace as Trace
import GenerativeTraceReadback
import GenerativeBranchPacket
import GenerativeBranchPacketAgreement
import GenerativeBranchArchive as Receipt

-- An arriving receipt can select a return or another ordinary demand.
-- The new vat independently admits the whole branch-dependent program.
module Model {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module Branch = GenerativeBranchPacket.Model Addr K T Answers
  private module Read = GenerativeBranchPacketAgreement.Model Addr K T Answers
  private module Readback = GenerativeTraceReadback.Model K T

  module At (table : Branch.Ports.M.Installation) {Γ} (s : G.Tel Γ) (c : K) where
    private module R where
      open Branch.Installed.Open table s c public using (Origin; key; address; packet; wire; Payload; paid-scope)
      open Read.Installed.Open table s c public using (reopened; matches)
    open Branch.Ports using (place)

    module After (o : R.Origin) {ss} {x y : N.ExprCode Γ L.key}
      (at-head : R.key o ≡ N.term x) (t : Trace.Steps ss x y) where
      private module Done = Readback.Complete (R.key o) (fst (R.paid-scope o)) at-head t
      open Done public using (route; joins)

      -- Both ends specify the whole payload, including the selected future
      -- after every independent arrival and paid inspection.
      future : (valid : G.Valid s) (paid : Receipt.Receipt s (R.wire o)) →
        PathP (λ i → R.Payload (place (route i))) (R.packet o) (R.reopened o paid)
      future valid paid = Done.readback (λ k → R.Payload (place k)) (R.packet o) (R.reopened o paid)
        (R.matches valid o paid)
