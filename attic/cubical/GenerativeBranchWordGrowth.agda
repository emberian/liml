{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeBranchWordGrowth where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr)
import GenerativeSequenceEncoding as E
import GenerativeTelescope as G
import GenerativeObservationPorts
import GenerativeBranchArchive as A
import GenerativeBranchPacket
import GenerativeBranchGrowth
import GenerativeBranchDonation

module Protocol {Addr : Type} (names : E.Names Addr) where
  module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
    private
      module Ports = GenerativeObservationPorts.Model Addr K T Answers using (module M)
      module Program = GenerativeBranchPacket.Model Addr K T Answers using (module Installed)

    module Installed (table : Ports.M.Installation) where
      private
        module Code = Program.Installed table using (module Open)
        module Growth = GenerativeBranchGrowth.Model.Installed Addr K T Answers table using (module At)
        module Donor = GenerativeBranchDonation.Protocol.Model.Installed names K T Answers table
          using (Offer; Receipt; module Open)

      module At {Γ} (s : G.Tel Γ) (c : K) (o : Code.Open.Origin s c) {y}
        (clock : Code.Open.address s c o i1 ≡ y) where
        private module Here = Growth.At s c o clock using (Route; traveled; Arrival; module Run; module Grow)

        module Extend {n r q u} {New : Type n} {Rim : Type r} (left : Rim → Here.Arrival) (right : Rim → New)
          (Permit : Here.Route → Type u) (Claim : Permit Here.traveled →
            (z : Pushout left right) (b : Here.Run.Branch) → Here.Run.Play b → Type q)
          (valid : G.Valid s) (archived : A.Receipt s (Code.Open.wire s c o)) where
          private module Seen = Here.Grow.Verified left right Permit Claim valid archived using (Checked; before; module Submitted)

          module Submit (ok : Permit Here.traveled) (old : Seen.Checked ok) (no-rim : Rim → ⊥)
            (offers : New → Donor.Offer) (checked : (n : New) → Donor.Receipt (offers n)) where
            private
              module Submitted = Seen.Submitted ok old using (credited; module Separate)
              module GrowthAt = Submitted.Separate no-rim using (Fresh; install; reply; installed; preserves; new-paid)
              module Ready = Here.Grow.Granted left right Permit Claim ok Submitted.credited using (Case; module Hole)
              module Hole = Ready.Hole using (resident; module VM)

            module Case (n : New) = Donor.Open.Evidence (offers n) (checked n) (Claim ok (inr n))
              using (Promise; donate; origin)

            -- The remote program for each new reply can have its own
            -- scope and cut. Its entire word stream was decoded and
            -- every reachable or pending continuation was type-checked.
            Payments = (n : New) → Case.Promise n
            fresh : Payments → GrowthAt.Fresh
            fresh proof n = Case.donate n (proof n)

            answer : Payments → Hole.VM.Play Hole.resident
            answer proof = GrowthAt.reply (fresh proof)

            installs : (proof : Payments) →
              Hole.VM.value Hole.resident (answer proof) ≡ GrowthAt.install (fresh proof)
            installs proof = GrowthAt.installed (fresh proof)

            keeps : (proof : Payments) (v : Here.Arrival) →
              Path (Ready.Case (inl v)) (Seen.before v , old v)
                (fst (Hole.VM.value Hole.resident (answer proof)) (inl v))
            keeps proof = GrowthAt.preserves (fresh proof)

            accepts : (proof : Payments) (n : New) →
              fst (Hole.VM.value Hole.resident (answer proof)) (inr n) ≡ Case.donate n (proof n)
            accepts proof = GrowthAt.new-paid (fresh proof)
