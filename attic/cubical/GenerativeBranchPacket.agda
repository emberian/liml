{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeBranchPacket where

open import Cubical.Foundations.Prelude
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeObservationSource as O
import GenerativeObservationPorts
import GenerativeBranchSource as B
import GenerativeBranchArchive as Archive
import GenerativeBranchRun
import GenerativeOrdinaryOpening
import GenerativeOrdinaryArchive

module Model {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module Ports = GenerativeObservationPorts.Model Addr K T Answers using (Port; place; module Installed; module M)
  module Sem = GenerativeBranchRun.Model Addr K T Answers using (module M; Environment; module Installed)
  private module Head = GenerativeOrdinaryOpening.Model Addr K T Answers using (module Installed)
  private module Store = GenerativeOrdinaryArchive.Model Addr K T Answers using (module Installed)

  module Installed (table : Ports.M.Installation) where
    private module In = Sem.Installed table using (run)
    private module Slot = Head.Installed table using (module At)

    module Open {Γ} (s : G.Tel Γ) (c : K) where
      private
        name : B.Block Addr s → L.Term Γ L.key
        name (B.demand h _) = O.Operand.key h

        -- The head is exposed, while the entire reply-dependent tree
        -- remains in the callback. A paid inspection can select which
        -- ordinary demand to perform next or return immediately.
        issue : (b : B.Block Addr s) (e : Sem.Environment s) →
          Slot.At.AtKey c (Sem.M.D.eval (name b) (fst e)) (In.run b e c)
        issue (B.demand (O.pay k u kd ud) r) (ρ , η) = _ , _ , refl

        module Core = Store.Installed.Store table c Archive.archive name
          (Sem.Environment s) fst (λ b e → In.run b e c) issue
      open Core public using
        (Origin; module Origin; seal; text; paid-scope; wire; key; address;
         Payload; module Front; program; resident; issued; openings; packet; enacted; source-plays; packets; read-end; module Capture)
