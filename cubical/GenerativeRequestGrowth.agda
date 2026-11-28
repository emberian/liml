{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRequestGrowth where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.HITs.Pushout.Base using (Pushout)
import PortableCallbackRegraft
import GenerativeRequestArchive
import GenerativeTelescope as G
import ResidentLanguage

-- Grow the reply domain of the actual suspended instruction. The old
-- branch includes its stopping world and the whole residual program.
module Model {ℓ} (K Ticket : Type ℓ) (Answers : K → Ticket → Type ℓ)
  (F : K → Type ℓ) (receipt : (k : K) → (Σ Ticket (Answers k)) ≃ F k) where
  private module P = ResidentLanguage.Machine.P K F (λ _ q → q) using (Program)
  private module R = ResidentLanguage.Machine K F (λ _ q → q) using (signature)

  module At {Γ} (T : G.Tel Γ) (x : K) (A : K → Type ℓ)
    (continue : (k : K) → F k → P.Program A k)
    (O : Type ℓ) (origin : O → GenerativeRequestArchive.Model.At.Origin K Ticket Answers F receipt T x A continue) where
    private
      module Frame = GenerativeRequestArchive.Model.At.WithOrigin.Frame K Ticket Answers F receipt T x A continue O origin using (Trip)
      module C = GenerativeRequestArchive.Model.At.WithOrigin.C K Ticket Answers F receipt T x A continue O origin using (destination; callback)
    module Run = PortableCallbackRegraft.For.Run R.signature A using (Branch; Play)

    module Reopen (o : O) {y : K} (clock : GenerativeRequestArchive.Model.At.SourceAt.key-path K Ticket Answers F receipt T x A continue (origin o) i1 ≡ y) where
      private
        module Before = GenerativeRequestArchive.Model.At.WithOrigin.Archive K Ticket Answers F receipt T x A continue O origin o using (at-cut)
        module Resume = GenerativeRequestArchive.Model.At.WithOrigin.Archive.Resume K Ticket Answers F receipt T x A continue O origin o clock using (whole)
        module Move = GenerativeRequestArchive.Model.At.WithOrigin.Archive.Resume.Move K Ticket Answers F receipt T x A continue O origin o clock using (arrived)
      here = Move.arrived

      original : F y → Run.Branch
      original v = C.destination here v , C.callback here v

      module Grow {n r q u} {New : Type n} {Rim : Type r}
        (left : Rim → F y) (right : Rim → New)
        (Check : Frame.Trip (Before.at-cut i0) here → Type u)
        (Claim : Check Resume.whole → (z : Pushout left right) (b : Run.Branch) → Run.Play b → Type q)
        = PortableCallbackRegraft.For.Grow R.signature A original left right (Check Resume.whole) Claim
