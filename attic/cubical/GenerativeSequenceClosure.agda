{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSequenceClosure where

open import Cubical.Foundations.Prelude
import GenerativeTelescope as G
import GenerativeSequencePacket

-- Reuse the original packet/archive implementation for a resident with
-- arbitrary checked inspection trees and arbitrarily many subsequent turns.
module Model {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module Seq = GenerativeSequencePacket.Model Addr K T Answers using (module Ports; module Sem; module Installed)

  module Installed (table : Seq.Ports.M.Installation) where
    private module Physical = Seq.Installed table using (module Out; module Open)

    module Open {Γ} (s : G.Tel Γ) (c : K) where
      module Code = Physical.Open s c using (Origin; address; wire; packets; module Origin; source-plays; seal; enacted)
      module Capture = Physical.Open.Capture s c
