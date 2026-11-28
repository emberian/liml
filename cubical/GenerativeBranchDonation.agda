{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeBranchDonation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
open import Cubical.Foundations.Univalence using (pathToEquiv)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeSequenceEncoding as E
open import GenerativeSequenceStream using (Words)
import GenerativeBranchSource as B
import GenerativeBranchArchive as A
import GenerativeBranchRun
import GenerativeBranchWords
import GenerativeBranchWordsExecution
import GenerativeObservationPorts

-- The inhabitants of a new reply fiber may be supplied by independently
-- verified programs from other vats. Each such donor names its own
-- telescope and start world and pays that scope at the receiving cut.
module Protocol {Addr : Type} (names : E.Names Addr) where
  private module W = GenerativeBranchWords.Protocol names using (send; Accepted; accept)

  module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
    private module S = GenerativeBranchRun.Model Addr K T Answers using (Environment; module Installed; module M)
    private module Port = GenerativeObservationPorts.Model Addr K T Answers using (Port; place; module Installed)

    module Installed (table : S.M.Installation) where
      private
        module VM = S.Installed table using (run)
        module Out = Port.Installed table using (To; compile; plays; module P; module R)
        module Receive = GenerativeBranchWordsExecution.Protocol.Model.Installed names K T Answers table
          using (receive; sound)

      Branch = Σ Port.Port Out.To
      Play : Branch → Type ℓ
      Play b = Out.R.Play (snd b)

      record Offer : Type ℓ where
        constructor offer
        field
          {arity} : L.Ctx
          scope : G.Tel arity
          valid : G.Valid scope
          code : B.Block Addr scope
          paid : S.Environment scope
          cut : K
      open Offer

      message : Offer → Words
      message o = W.send (A.archive (code o))

      Receipt : Offer → Type
      Receipt o = W.Accepted (scope o) (message o)

      module Open (o : Offer) (receipt : Receipt o) where
        source = VM.run (code o) (paid o) (cut o)
        authored : Branch
        authored = Port.place (cut o) , Out.compile source
        received : Branch
        received = Port.place (cut o) , Out.compile (Receive.receive receipt (paid o) (cut o))

        checked : authored ≡ received
        checked i = Port.place (cut o) , Out.compile
          (Receive.sound (valid o) (code o) receipt (paid o) (cut o) i)

        module Evidence {q} (Fact : (b : Branch) → Play b → Type q) where
          -- The donor proves its advertised fact over each source play.
          -- Every physical play of its compiled program has such a source
          -- play; transfer along the particular inverse witness.
          Promise = (r : Out.P.Play source) → Fact authored (fst (Out.plays source) r)

          promise : Promise →
            (r : Play authored) → Fact authored r
          promise proof r = subst (Fact authored) (secEq (Out.plays source) r)
            (proof (invEq (Out.plays source) r))

          -- The reconstructed proof can inspect the actual program and
          -- its independent future play, including the later requests.
          preserves : ((p : Play authored) → Fact authored p) ≃ ((p : Play received) → Fact received p)
          preserves = pathToEquiv (λ i → (p : Play (checked i)) → Fact (checked i) p)

          donate : Promise →
            Σ[ b ∈ Branch ] ((p : Play b) → Fact b p)
          donate proof = received , fst preserves (promise proof)

          origin : (proof : Promise) →
            Path (Σ[ b ∈ Branch ] ((p : Play b) → Fact b p))
              (authored , promise proof) (donate proof)
          origin proof i = checked i , transport-filler (λ j → (p : Play (checked j)) → Fact (checked j) p)
            (promise proof) i
