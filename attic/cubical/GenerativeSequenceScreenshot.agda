{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSequenceScreenshot where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; fiber; invEq; retEq)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma using (Σ-cong-equiv)
import GenerativeTelescope as G
import GenerativeObservationArchive as A
import GenerativeObservationSequence as Q
import GenerativeSequenceReceipt as Archive
import GenerativeSequenceRun
import HandlerFrontier as HF
import ConversionFrame

module Model {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module S = GenerativeSequenceRun.Model Addr K T Answers using (module M; Environment; supply)
  module Installed (table : S.M.Installation) where
    private module R = GenerativeSequenceRun.Model.Installed Addr K T Answers table using (Resident; head; run; module P)
    private module Machine = S.M.Installed table using (sig)
    private module H = HF.Checkpoints Machine.sig using (Trace; after; module Pending)
    module Frame = ConversionFrame.Paths R.Resident using (Point; Trip; join; total; associate)

    -- The shipping image names both the checked normal frame and every
    -- remaining normal frame. The current turn can stop inside a guarded
    -- method. A completed turn can park just before the next ordinary call.
    module Open {Γ} (s : G.Tel Γ) (f : A.Frame Addr Γ) (later : Archive.Wire Addr (Q.result-arity Γ))
      (head-ok : A.Receiver.Receipt s f) (tail-ok : Archive.Receipt (Q.output s) later)
      (e : S.Environment s) (c : K) where

      source = Archive.reopen s (Q.followed f later) (head-ok , tail-ok)
      resident = R.run source e c
      first = R.head (A.Receiver.reopen s f head-ok) e c
      next : (x : K) → S.M.Paid → R.Resident x
      next x paid = R.run (Archive.reopen (Q.output s) later tail-ok) (S.supply s e paid) x
      private module Waiting = H.Pending next using (resume; inspect; completions; observed-completions)

      module Park (n : ℕ) (history : H.Trace n first) where
        cut = fst (H.after n first history)
        saved : Frame.Point
        saved = cut , Waiting.resume n first history

        -- A completion includes the path showing its *particular*
        -- read/arrival history agrees with this image.
        Compatible : Type ℓ
        Compatible = fiber (Waiting.inspect n first) history

        record Image : Type ℓ where
          constructor screenshot
          field
            current : Frame.Point
            route : Frame.Trip saved current
        open Image public

        travel : (y : K) (clock : cut ≡ y) → Image
        travel y clock = screenshot (y , R.P.move clock (snd saved))
          (clock , transport-filler (λ i → R.Resident (clock i)) (snd saved))

        forward : (img : Image) {z : Frame.Point} → Frame.Trip (current img) z → Image
        forward (screenshot _ path) more = screenshot _ (Frame.join path more)

        -- Restoring a later clock returns independently chosen future
        -- answers to the recorded requests and method invocations.
        replay : (img : Image) → Compatible ≃ R.P.Play (snd (current img))
        replay img = Waiting.completions n first history ∙ₑ
          pathToEquiv (λ i → R.P.Play (snd (Frame.total (route img) i)))

        -- A fact may mention every received warrant and the identification
        -- of its prefix, including higher paths in this very history.
        proofs : ∀ {v} (img : Image) (Fact : Compatible → Type v) →
          (Σ Compatible Fact) ≃ (Σ[ future ∈ R.P.Play (snd (current img)) ] Fact (invEq (replay img) future))
        proofs img Fact = Σ-cong-equiv (replay img)
          (λ w → pathToEquiv (cong Fact (sym (retEq (replay img) w))))

        -- Observations indexed by the actual terminal cut and dependent
        -- paid result are transported with the replayed execution.
        outcomes : ∀ {v} (img : Image) (Fact : Σ K (λ _ → S.M.Paid) → Type v) →
          fiber (λ (u : Σ[ p ∈ R.P.Play resident ] Fact (R.P.end resident p , R.P.value resident p)) →
                   Waiting.inspect n first (fst u)) history ≃
          (Σ[ p ∈ R.P.Play (snd (current img)) ]
            Fact (R.P.end (snd (current img)) p , R.P.value (snd (current img)) p))
        outcomes img Fact = Waiting.observed-completions n first history Fact ∙ₑ
          pathToEquiv (λ i → let r = snd (Frame.total (route img) i) in
            Σ[ p ∈ R.P.Play r ] Fact (R.P.end r p , R.P.value r p))
