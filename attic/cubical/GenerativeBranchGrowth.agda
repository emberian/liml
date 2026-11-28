{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeBranchGrowth where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Empty.Base as Empty using (⊥)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)
import GenerativeTelescope as G
import GenerativeBranchArchive as Wire
import GenerativeObservationPorts
import GenerativeBranchPacket
import GenerativeBranchPacketAgreement
import FiberGrowth
import SeparatedGrowth

-- A change of reply domain takes place at the actual reissued branch
-- packet. Old and new replies may be identified along an arbitrary rim.
module Model {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private
    module Port = GenerativeObservationPorts.Model Addr K T Answers using (Port; place; gate; module M; module Installed)
    module Packet = GenerativeBranchPacket.Model Addr K T Answers using (module Installed)
    module Read = GenerativeBranchPacketAgreement.Model Addr K T Answers using (module Installed)

  module Installed (table : Port.M.Installation) where
    private
      module Out = Port.Installed table using (F; To; module R)
      module P = Packet.Installed table using (module Open)

    module At {Γ} (s : G.Tel Γ) (c : K) (o : P.Open.Origin s c) {y : K}
         (clock : P.Open.address s c o i1 ≡ y) where
      private module Snap = P.Open.Capture.Resume s c o clock using (Route; whole; landed)

      module Run where
        Branch = Σ Port.Port Out.To
        Play : Branch → Type ℓ
        Play b = Out.R.Play (snd b)
      Arrival = Out.F (Port.place y)
      Route = Snap.Route
      traveled = Snap.whole

      branch : P.Open.Payload s c (Port.place y) → Arrival → Run.Branch
      branch p v = p .snd .fst v , p .snd .snd v
      original : Arrival → Run.Branch
      original = branch Snap.landed

      module Grow {n r q u} {New : Type n} {Rim : Type r} (left : Rim → Arrival) (right : Rim → New)
        (Permit : Route → Type u) (Claim : Permit traveled →
          (z : Pushout left right) (b : Run.Branch) → Run.Play b → Type q) where
        Retained : Permit traveled → Type _
        Retained ok = (v : Arrival) (p : Run.Play (original v)) → Claim ok (inl v) (original v) p

        module Granted (ok : Permit traveled) (keep : Retained ok) where
          Case : Pushout left right → Type _
          Case z = Σ[ b ∈ Run.Branch ] ((p : Run.Play b) → Claim ok z b p)
          private module Grown = FiberGrowth.Growth left right Case using (Residual; restrict; growth-obligations; extend; module Await)

          saved : (v : Arrival) → Case (inl v)
          saved v = original v , keep v
          Image = fiber Grown.restrict saved
          -- A repair includes a paid continuation for each new reply and
          -- a path of whole paid cases on every identification. The path
          -- carries the proof family along with the callable program.
          Repairs = Grown.Residual saved
          survives : Image ≃ Repairs
          survives = Grown.growth-obligations saved
          resume : Repairs → (z : Pushout left right) → Case z
          resume = Grown.extend saved
          old-still-runs : (d : Repairs) (v : Arrival) → resume d (inl v) ≡ saved v
          old-still-runs d v = refl

          -- The missing paid cases are a guarded hole in this specific
          -- arrived image. Its request can finish only upon receiving
          -- the new branches and proof paths on all attached seams.
          module Hole = Grown.Await saved using (resident; answer; arrived; reuse-old; use-new; use-seam; module VM)
          requests : Hole.VM.Play Hole.resident ≃ Repairs
          requests = isoToEquiv (iso fst Hole.answer (λ _ → refl) (λ _ → refl))

          merge-path : Image → (a b : Rim) → right a ≡ right b → original (left a) ≡ original (left b)
          merge-path (whole , old) a b same = sym (λ i → old i (left a) .fst) ∙
            cong (λ z → whole z .fst) (push a ∙ cong inr same ∙ sym (push b)) ∙
            (λ i → old i (left b) .fst)

          -- For disjoint growth the vat supplies exactly the new
          -- programs and their play-indexed evidence. It may inspect
          -- the computed old and new clauses without a seam transport.
          module Separate (no-rim : Rim → ⊥) where
            private
              module NewPart = SeparatedGrowth.At left right
                (λ z → Σ[ b ∈ Run.Branch ] ((p : Run.Play b) → Claim ok z b p))
                (λ v → original v , keep v) no-rim
            open NewPart public using (Fresh; install; old-paid; new-paid)
            enough : Image ≃ Fresh
            enough = NewPart.only-new

            -- A remote vat supplies only the new paid cases. Running
            -- the guarded hole with that independent arrival installs
            -- the same extension as the direct separated constructor.
            reply : (fresh : Fresh) → Hole.VM.Play Hole.resident
            reply fresh = Hole.answer (fresh , λ s → Empty.rec (no-rim s))

            installed : (fresh : Fresh) → Hole.VM.value Hole.resident (reply fresh) ≡ install fresh
            installed fresh = refl

        Live = Σ[ ok ∈ Permit traveled ] Σ (Retained ok) (Granted.Image ok)
        revoked : (Permit traveled → ⊥) → Live → ⊥
        revoked deny (ok , _) = deny ok

        -- The receiver may establish the old fact from its own independent
        -- recheck. Move that fact along the exact equality of its reissued
        -- packet with the one in the archive, allowing proof-relevant Claim.
        module Verified (valid : G.Valid s) (receipt : Wire.Receipt s (P.Open.wire s c o)) where
          private
            module Fresh = Read.Installed.Open.Resume table s c valid o receipt clock
              using (reissued; at-new-cut)
          before : Arrival → Run.Branch
          before = branch Fresh.reissued
          Checked : (ok : Permit traveled) → Type _
          Checked ok = (v : Arrival) (p : Run.Play (before v)) → Claim ok (inl v) (before v) p

          retain : (ok : Permit traveled) → Checked ok ≃ Retained ok
          retain ok = pathToEquiv (λ i → (v : Arrival) →
            let b = branch (Fresh.at-new-cut i) v in (p : Run.Play b) → Claim ok (inl v) b p)

          module Submitted (ok : Permit traveled) (old : Checked ok) where
            credited : Retained ok
            credited = fst (retain ok) old

            old-line : (v : Arrival) →
              Path (Σ[ b ∈ Run.Branch ] ((p : Run.Play b) → Claim ok (inl v) b p))
                (before v , old v) (original v , credited v)
            old-line v i = branch (Fresh.at-new-cut i) v , transport-filler
              (λ j → (v : Arrival) → let b = branch (Fresh.at-new-cut j) v in
                (p : Run.Play b) → Claim ok (inl v) b p) old i v

            module Separate (no-rim : Rim → ⊥) where
              private module NewPart = Granted.Separate ok credited no-rim using (Fresh; install; old-paid; new-paid; enough; reply; installed)
              open NewPart public using (Fresh; install; new-paid; enough; reply; installed)

              preserves : (fresh : Fresh) (v : Arrival) →
                Path (Σ[ b ∈ Run.Branch ] ((p : Run.Play b) → Claim ok (inl v) b p))
                  (before v , old v) (fst (install fresh) (inl v))
              preserves fresh v = old-line v ∙ sym (NewPart.old-paid fresh v)
