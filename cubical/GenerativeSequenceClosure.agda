{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSequenceClosure where

open import Cubical.Foundations.Prelude
import GenerativeTelescope as G
import GenerativeSequencePacket
import PortableClosureArchive

-- Reuse the original packet/archive implementation for a resident with
-- arbitrary checked inspection trees and any number of outstanding turns.
module Model {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module Seq = GenerativeSequencePacket.Model Addr K T Answers using (module Ports; module Sem; module Installed)

  module Installed (table : Seq.Ports.M.Installation) where
    private module Physical = Seq.Installed table using (module Out; module Open)

    module Open {Γ} (s : G.Tel Γ) (c : K) where
      module Code = Physical.Open s c using (Origin; address; wire; packets; module Origin; source-plays; seal; enacted)
      private
        module Saved = PortableClosureArchive.Protocol.At Seq.Ports.Port Physical.Out.F Seq.Ports.gate
          (Seq.Ports.place c) (λ _ → Seq.Sem.M.Paid) Code.Origin
          (λ o i → Seq.Ports.place (Code.address o i)) Code.packets

      module Capture (o : Code.Origin) where
        open Saved.Archive o using (at-cut; prefix) public
        module Resume {y : K} (clock : Code.address o i1 ≡ y) where
          private module Home = Saved.Archive.Resume o (cong Seq.Ports.place clock)
          open Home using (whole; parked; exact-clock; old-origin) public
          arrived = Home.Move.arrived

          -- The witness is an equality of the saved *whole normal
          -- source*, including all method addresses and future turns.
          old-wire : Code.wire (fst (Saved.C.stamp arrived)) ≡ Code.wire o
          old-wire = cong Code.wire old-origin

          module Report {v} (Fact : (a : Saved.Frame.Point) (r : Saved.C.reply a) →
                                      Physical.Out.R.Play (Saved.C.callback a r) → Type v) where
            open Home.Report Fact using (restore; in-stages) public
