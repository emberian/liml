{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSequenceBranchImage where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; invEq; retEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Bool using (Bool; false; true; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
import GenerativeObservationRouting as R
import GenerativeSequenceRun
import GenerativeSequenceReadback
import GenerativeSequenceReceipt as A
import GenerativeSequenceRouting as C
import HandlerFrontier

private
  module VM = R.Live using (sig; module P)
  module H = HandlerFrontier.Checkpoints VM.sig using (Trace; after)
  module Read = GenerativeSequenceReadback.Model.Installed R.Method Bool Unit (λ k _ → R.Answer k) R.table using (same)
  module Run = GenerativeSequenceRun.Model.Installed R.Method Bool Unit (λ k _ → R.Answer k) R.table using (Resident; run)

-- Both histories stop at physical world false just after the same method
-- address authorized a read. The raw ticket token was tt in both histories.
prefix : Bool → H.Trace 2 C.program
prefix b = (tt , b) , tt , tt*

private
  source-left : VM.P.Play (snd (H.after 2 C.program (prefix false))) ≃ Bool
  source-left = isoToEquiv (iso (λ p → p .fst .snd) (λ b → (tt , b) , tt*)
    (λ _ → refl) (λ { ((tt , _) , tt*) → refl }))

  source-right : VM.P.Play (snd (H.after 2 C.program (prefix true))) ≃ Unit
  source-right = isoToEquiv (iso (λ p → p .fst .snd) (λ u → (tt , u) , tt*)
    (λ _ → refl) (λ { ((tt , tt) , tt*) → refl }))

-- The cut comparison uses only equality of the open machines. The same
-- classification thus applies after normalization and after word ingress.
module Replayed (received : Run.Resident false) (line : C.program ≡ received) where
  parked : Bool → H.Trace 2 received
  parked b = transport (λ i → H.Trace 2 (line i)) (prefix b)

  residual : Bool → Σ Bool (VM.P.Program (λ _ → R.M.Paid))
  residual b = H.after 2 received (parked b)

  private
    tracked : (b : Bool) → H.after 2 C.program (prefix b) ≡ residual b
    tracked b i = H.after 2 (line i) (transport-filler (λ j → H.Trace 2 (line j)) (prefix b) i)

    futures : (b : Bool) → VM.P.Play (snd (residual b)) ≃ VM.P.Play (snd (H.after 2 C.program (prefix b)))
    futures b = invEquiv (pathToEquiv (λ i → VM.P.Play (snd (tracked b i))))

  same-stop : fst (residual false) ≡ fst (residual true)
  same-stop = sym (cong fst (tracked false)) ∙ cong fst (tracked true)

  two : VM.P.Play (snd (residual false)) ≃ Bool
  two = futures false ∙ₑ source-left

  one : VM.P.Play (snd (residual true)) ≃ Unit
  one = futures true ∙ₑ source-right

  -- Even an equivalence of the two continuation spaces is impossible.
  distinct : VM.P.Play (snd (residual false)) ≃ VM.P.Play (snd (residual true)) → ⊥
  distinct e = false≢true (sym (retEq collapse false) ∙
    cong (invEq collapse) (λ _ → tt) ∙ retEq collapse true)
    where collapse = invEquiv two ∙ₑ e ∙ₑ one

module Open (ok : A.Receipt R.cut C.wire) where
  received = Run.run (A.reopen R.cut C.wire ok) (R.ρ , R.origin) false
  open Replayed received (Read.same C.valid C.source ok (R.ρ , R.origin) false)
    public using (parked; residual; same-stop; two; one; distinct)
