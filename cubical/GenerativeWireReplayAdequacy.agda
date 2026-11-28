{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeWireReplayAdequacy where

open import Cubical.Foundations.Prelude hiding (Sub)
import GenerativeAnnotationCheck as C
import GenerativeAnnotatedMap as M
import GenerativeWireShipment as Wire
import GenerativeWireReplay
import GenerativeWarrantStructural

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  module Replay = GenerativeWireReplay.Model Key Ticket Answers using (module At; module I; module D)
  module Structural = GenerativeWarrantStructural.Model Key Ticket Answers using (substW)

  module At {Γ Δ a} (c : Wire.Code Γ Δ a) (h : M.Accepted (Wire.shipment c)) where
    module Q = Replay.At c h
    module I = Replay.I
    module D = Replay.D

    -- The computed variable receipts satisfy substitution for every body,
    -- including a parked higher-order redex or a dependent reply projection.
    paid : Q.PaidRun
    paid w@(δ , η) = Structural.substW Q.σ Q.fit
      (C.typing Q.Loaded.V (Wire.Code.program c) Q.Loaded.okay)
      δ η (D.subEnv Q.σ δ) (snd (I.on Q.Loaded.route w)) (λ _ → refl) (Q.paid-slot w)

    installed : PathP (λ i → I.Typed {Ω = Q.E.Ψ} (Q.families i)) Q.source-result Q.Loaded.replay
    installed = Q.replay paid
