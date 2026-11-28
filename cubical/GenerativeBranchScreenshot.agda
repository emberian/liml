{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeBranchScreenshot where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Foundations.Equiv using (_≃_; invEq; fiber)
import GenerativeTelescope as G
import GenerativeSequenceEncoding as Names
import GenerativeBranchArchive as A
import GenerativeBranchWords
import GenerativeBranchWordsExecution
import GenerativeBranchRun
import GenerativeBranchArchiveStability
import HandlerFrontier as HF
import PortableHistory

module Protocol {Addr} (methods : Names.Names Addr) where
  private module Wire = GenerativeBranchWords.Protocol methods using (Accepted; unique)

  module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
    private module Source = GenerativeBranchRun.Model Addr K T Answers using (Environment; module M; module Installed)

    module Installed (table : Source.M.Installation) where
      private
        module VM = Source.Installed table using (Resident; run; module P)
        module Machine = Source.M.Installed table using (sig)
        module Read = GenerativeBranchWordsExecution.Protocol.Model.Installed methods K T Answers table using (receive)
        module Stable = GenerativeBranchArchiveStability.Model.Installed Addr K T Answers table using (recheck)
        module Hist = PortableHistory.Model Machine.sig (λ _ → Source.M.Paid) using (module Open; module Frame)
        module H = HF.Checkpoints Machine.sig using (Trace; after)

      -- Start from actual received words. The independent vat may decode
      -- a different but equal syntax, choose different typing derivations,
      -- and install a tracked realization of the captured paid scope.
      recheck : ∀ {Γ} {s : G.Tel Γ} {ws} (V : G.Valid s) (left right : Wire.Accepted s ws)
        {e d : Source.Environment s} (scope : e ≡ d) {c c′ : K} (clock : c ≡ c′) →
        PathP (λ i → VM.Resident (clock i)) (Read.receive left e c) (Read.receive right d c′)
      recheck {s = s} V (b , l , h) (b′ , r , h′) scope clock i = same (scope i) (clock i) i
        where
        edge = Wire.unique (l ∙ sym r)
        checked = transport-filler (cong (A.Receipt s) edge) h
        same : (e : Source.Environment s) (c : K) →
          VM.run (A.reopen s b h) e c ≡ VM.run (A.reopen s b′ h′) e c
        same e c = (λ j → VM.run (A.reopen s (edge j) (checked j)) e c) ∙
          Stable.recheck V b′ (checked i1) h′ {e = e} refl {c = c} refl

      module Open {Γ} {s : G.Tel Γ} {ws} (V : G.Valid s) (admit : Wire.Accepted s ws)
        (e : Source.Environment s) (c : K) (n : ℕ) where
        program = Read.receive admit e c
        private module Before = Hist.Open program n
        open Before public using (Trace; history; residual; completions)

        module Capture (t : Trace) where
          private module Saved = Before.Park t using (Image; at; play; proof)
          module Reload (again : Wire.Accepted s ws) {e′ : Source.Environment s} (scope : e ≡ e′)
            {c′ : K} (clock : c ≡ c′) where
            future = Read.receive again e′ c′
            line = recheck V admit again scope clock
            received : H.Trace n future
            received = transport (λ i → H.Trace n (line i)) t
            point = H.after n future received

            -- This point includes the actual physical cut reached by the
            -- old prefix and the entire future dependent program at it.
            tracked : residual t ≡ point
            tracked i = H.after n (line i) (transport-filler (λ j → H.Trace n (line j)) t i)
            image : Saved.Image
            image = Saved.at point (cong fst tracked , (λ i → snd (tracked i)))

            independent : fiber history t ≃ VM.P.Play (snd point)
            independent = Saved.play image
            certificate : ∀ {v} (Q : fiber history t → Type v) → Σ (fiber history t) Q ≃
              (Σ[ run ∈ VM.P.Play (snd point) ] Q (invEq independent run))
            certificate = Saved.proof image
