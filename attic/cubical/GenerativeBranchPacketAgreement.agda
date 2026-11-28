{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeBranchPacketAgreement where

open import Cubical.Foundations.Prelude
import GenerativeTelescope as G
import GenerativeObservationSource as O
import GenerativeBranchSource as B
import GenerativeBranchArchive as Archive
import GenerativeBranchPacket
import GenerativeBranchReadback

module Model {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module Base = GenerativeBranchPacket.Model Addr K T Answers using (module Ports; module Sem; module Installed)
  private module D = Base.Sem.M.D

  module Installed (table : Base.Ports.M.Installation) where
    private module Physical = Base.Installed table using (module Open)
    private module Read = GenerativeBranchReadback.Model.Installed Addr K T Answers table using (same)
    open Base.Ports using (place)

    module Open {Γ} (s : G.Tel Γ) (c : K) where
      open Physical.Open s c using (Origin; wire; key; address; Payload; packet; packets; text; paid-scope; seal; module Front; read-end; module Capture)

      other : (o : Origin) → Archive.Receipt s (wire o) → Origin
      other o h = seal (Archive.reopen s (wire o) h) (paid-scope o)

      reopened : (o : Origin) → Archive.Receipt s (wire o) → Payload (place (address o i1))
      reopened o@(seal (B.demand (O.pay k u _ _) r) e) h = packet (other o h)

      private
        along : (v : G.Valid s) (o : Origin) (h : Archive.Receipt s (wire o)) →
          PathP (λ i → Payload (place (D.normalization (key o) (fst (paid-scope o)) i)))
            (packet o) (reopened o h)
        along v (seal b@(B.demand (O.pay k u _ _) r) e) h@((_ , _) , _) i =
          Front.encode {k = D.normalization k (fst e) i} {p = Read.same v b h e c i} (_ , _ , refl)

      -- A new vat checks every potential branch of the archived source,
      -- and its packet is compared at the endpoint of the *saved* clock.
      -- The equality includes every independent arrival and the checked
      -- choice of how many additional ordinary requests to issue.
      matches : (v : G.Valid s) (o : Origin) (h : Archive.Receipt s (wire o)) →
        packets o i1 ≡ reopened o h
      matches v o h = read-end o (reopened o h) (along v o h)

      module Resume (v : G.Valid s) (o : Origin) (h : Archive.Receipt s (wire o))
        {y} (clock : address o i1 ≡ y) where
        private module Reopen = Capture.Resume o clock
        open Reopen.Fresh (reopened o h) (matches v o h) public using (reissued; at-new-cut; module Evidence)
