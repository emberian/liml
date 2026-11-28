{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeWireArchive where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
import GenerativeTelescope as G
import GenerativeWirePacket as R
import GenerativeAnnotatedArchive as Archive

module Model {ℓ} (K Ticket : Type ℓ) (Answers : K → Ticket → Type ℓ)
  (F : K → Type ℓ) (receipt : (k : K) → (Σ Ticket (Answers k)) ≃ F k) where
  module ArchiveAt = Archive.Model K Ticket Answers F receipt using (module M; module At)
  module M = ArchiveAt.M using (module P)

  -- The cold decoder returns this opening after checking the declarations
  -- and all four operands. A host world is supplied at the actual cut.
  module At {Γ} (T : G.Tel Γ) (valid : G.Valid T) (wire : R.Packet)
    (o : R.At.Opening T valid wire) (x : K) (B : K → Type ℓ)
    (continue : (k : K) → F k → M.P.Program B k) where
    module O = R.At.Opening o
    module Host = ArchiveAt.At T valid x B continue using (World; Stored; store; module Park)

    store : Host.World → Host.Stored
    store γ = Host.store O.operands O.receipt γ

    module Park (γ : Host.World) where
      module P = Host.Park (store γ) using (module Source; module AtClock; restored; restored-wire; observed; residual)

      -- Read off the actual unindexed input after parking the raw
      -- computation, advancing its key, and choosing a new clock path.
      reopened : ∀ {y} (path : P.Source.key-path i1 ≡ y) →
        R.emit (P.restored path) ≡ wire
      reopened p = cong R.emit (P.restored-wire p) ∙ O.exact

      external-clock : ∀ {y} (path : P.Source.key-path i1 ≡ y) →
        sym P.Source.key-path ∙ P.observed path ≡ path
      external-clock = P.residual
