{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSequencePacket where

open import Cubical.Foundations.Prelude
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeObservationSource as O
import GenerativeObservationSequence as Q
import GenerativeObservationPorts
import GenerativeSequenceRun
import GenerativeSequenceReceipt as Receipt
import GenerativeOrdinaryOpening
import GenerativeOrdinaryArchive

module Model {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module Ports = GenerativeObservationPorts.Model Addr K T Answers using (Port; place; gate; module Installed; module M)
  module Sem = GenerativeSequenceRun.Model Addr K T Answers using (module M; Environment; supply; module Installed)
  private module Head = GenerativeOrdinaryOpening.Model Addr K T Answers using (module Installed)
  private module Store = GenerativeOrdinaryArchive.Model Addr K T Answers using (module Installed)

  module Installed (table : Ports.M.Installation) where
    module Out = Ports.Installed table using (F; To; compile; plays; module R)
    private module In = Sem.Installed table using (run)
    private module Slot = Head.Installed table using (module At)

    module Open {Γ} (s : G.Tel Γ) (c : K) where
      first : Q.Source Addr s → O.Frame Addr s
      first (Q.finish f) = f
      first (Q.followed f _) = f

      private
        name : Q.Source Addr s → L.Term Γ L.key
        name x = O.Operand.key (O.Frame.head (first x))

        issue : (b : Q.Source Addr s) (e : Sem.Environment s) →
          Slot.At.AtKey c (Sem.M.D.eval (name b) (fst e)) (In.run b e c)
        issue (Q.finish (O.ask (O.pay k u kd ud) r)) (ρ , η) = _ , _ , refl
        issue (Q.followed (O.ask (O.pay k u kd ud) r) t) (ρ , η) = _ , _ , refl

        module Core = Store.Installed.Store table c Receipt.archive name
          (Sem.Environment s) fst (λ b e → In.run b e c) issue
      open Core public using
        (Origin; module Origin; seal; text; paid-scope; wire; key; address;
         Payload; module Front; program; resident; issued; openings; packet; enacted; source-plays; packets; read-end; module Capture)
