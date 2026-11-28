{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeBranchArchiveRelay where

open import Cubical.Foundations.Prelude
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as Z
import GenerativeBranchRun
import GenerativeBranchArchive as W
import GenerativeBranchArchiveMap as Wire
import GenerativeBranchReadback
import GenerativeBranchRegraft

module Model {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module S = GenerativeBranchRun.Model Addr K T Answers using (module M; Environment; module Installed)
  private module Map = GenerativeBranchRegraft.Model Addr K T Answers using (Tracks; module Installed)

  module Installed (table : S.M.Installation) where
    private
      module R = S.Installed table using (run; Resident)
      module N = GenerativeBranchReadback.Model.Installed Addr K T Answers table using (same)
      module Move = Map.Installed table using (regraft)

    -- A relay rewrites only normal code; a second vat independently
    -- checks that code in its own telescope. Its programs agree with the
    -- captured vat over the actual supplied lexical and physical tracks.
    receive : ∀ {Γ Δ} {s : G.Tel Γ} {u : G.Tel Δ} (V : G.Valid u)
      (σ : L.Sub Γ Δ) (fit : Z.SubFit s u σ)
      (b : W.Block Addr Γ) (old : W.Receipt s b) (new : W.Receipt u (Wire.map σ b))
      (receiver : S.Environment u) (captured : S.Environment s) →
      Map.Tracks s u σ fit receiver captured → {c d : K} (clock : c ≡ d) →
      PathP (λ i → R.Resident (clock i))
        (R.run (W.reopen u (Wire.map σ b) new) receiver c) (R.run (W.reopen s b old) captured d)
    receive {s = s} {u} V σ fit b old new receiver captured tracks {c} clock =
      received ◁ Move.regraft σ fit receiver captured tracks (W.reopen s b old) clock
      where
      module Shipment = Wire.Checked σ fit b old
      h = transport-filler (cong (W.Receipt u) Shipment.exact) new
      received : R.run (W.reopen u (Wire.map σ b) new) receiver c ≡ R.run Shipment.source receiver c
      received = (λ i → R.run (W.reopen u (Shipment.exact i) (h i)) receiver c) ∙
        sym (N.same V Shipment.source (h i1) receiver c)
