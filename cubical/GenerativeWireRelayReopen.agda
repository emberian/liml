{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeWireRelayReopen where

open import Cubical.Foundations.Prelude
import GenerativePaidConversion
import GenerativeWireShipment
import GenerativeWireRelay
import GenerativeWireRelayShipment

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  private module Proof = GenerativePaidConversion.Model Key Ticket Answers using (fixed)

  module At {Γ Δ Θ a b} (l r : GenerativeWireShipment.Payload)
    (paid : GenerativeWireRelay.Check.Receipt {Γ} {Δ} {Θ} {a} {b} l r) where
    -- The third vat separately receives the new raw packet. Its parse,
    -- arg-type derivations and cut proofs can differ from the two sources.
    -- The entire map and reindexed program agree with their sequential action.
    open GenerativeWireRelayShipment.Model.Joined Key Ticket Answers Proof.fixed l r paid public
      using (map-agrees; regenerated; replay)
