{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRequestGrowth where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; fiber)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)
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
    private module Host = GenerativeRequestArchive.Model.At.WithOrigin K Ticket Answers F receipt T x A continue O origin using (module Archive; module C; module Frame)
    module Run = PortableCallbackRegraft.For.Run R.signature A using (Branch; Play)

    module Reopen (o : O) {y : K} (clock : GenerativeRequestArchive.Model.At.SourceAt.key-path K Ticket Answers F receipt T x A continue (origin o) i1 ≡ y) where
      private module Resume = Host.Archive.Resume o clock using (whole; module Move)
      here = Resume.Move.arrived

      original : F y → Run.Branch
      original v = Host.C.destination here v , Host.C.callback here v

      module Grow {n r q u} {New : Type n} {Rim : Type r}
        (left : Rim → F y) (right : Rim → New)
        (Check : Host.Frame.Trip (Host.Archive.at-cut o i0) here → Type u)
        (Claim : Check Resume.whole → (z : Pushout left right) (b : Run.Branch) → Run.Play b → Type q)
        = PortableCallbackRegraft.For.Grow R.signature A original left right (Check Resume.whole) Claim
