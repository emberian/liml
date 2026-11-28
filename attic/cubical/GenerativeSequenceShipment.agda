{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSequenceShipment where

open import Cubical.Foundations.Prelude
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeNormalWords as Normal
import GenerativeObservationSequence as Q
import GenerativeSequenceEncoding as E
import GenerativeSequenceRun
import GenerativeSequenceReadback
import GenerativeSequenceReceipt as R

private
  operands : E.Operands
  E.Operands.write operands = Normal.normal
  E.Operands.read operands = Normal.parse
  E.Operands.round operands = Normal.round

module Protocol {Addr : Type} (methods : E.Names Addr) where
  open E.Using methods operands public using (send; parse; round; unique; decode; Accepted; accept)

  from-source : ∀ {Γ} {s : G.Tel Γ} (V : G.Valid s) (src : Q.Source Addr s) →
    Accepted s (send (R.archive src))
  from-source V src = R.archive src , refl , R.complete V src

  module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
    private module S = GenerativeSequenceRun.Model Addr K T Answers using (module M; Environment; module Installed)

    module Installed (table : S.M.Installation) where
      private module VM = S.Installed table using (Resident; run)
      private module Norm = GenerativeSequenceReadback.Model.Installed Addr K T Answers table using (same)

      receive : ∀ {Γ} {s : G.Tel Γ} {ws} → Accepted s ws → S.Environment s → (c : K) → VM.Resident c
      receive {s = s} (w , _ , ok) = VM.run (R.reopen s w ok)

      -- Any receiving parser/check proof for the *actual words* recovers
      -- the same open machine at this paid scope, over any reply family.
      sound : ∀ {Γ} {s : G.Tel Γ} (V : G.Valid s) (src : Q.Source Addr s)
        (ok : Accepted s (send (R.archive src))) (e : S.Environment s) (c : K) →
        VM.run src e c ≡ receive ok e c
      sound {s = s} V src (w , code , h) e c =
        Norm.same V src (transport (cong (R.Receipt s) route) h) e c ∙
        (λ i → VM.run (R.reopen s (route (~ i)) (transport-filler (cong (R.Receipt s) route) h (~ i))) e c)
        where route = unique code
