{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSequencePacketAgreement where

open import Cubical.Foundations.Prelude
import GenerativeTelescope as G
import GenerativeObservationSource as O
import GenerativeObservationSequence as Q
import GenerativeObservationArchive as A
import GenerativeSequenceReceipt as Receipt
import GenerativeSequenceRun
import GenerativeSequencePacket
import GenerativeSequenceReadback

module Model {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module Base = GenerativeSequencePacket.Model Addr K T Answers using (module Ports; module Sem; module Installed)
  private module D = Base.Sem.M.D

  module Installed (table : Base.Ports.M.Installation) where
    private module Physical = Base.Installed table using (module Out; module Open)
    private module Read = GenerativeSequenceReadback.Model.Installed Addr K T Answers table using (same)
    open Base.Ports using (place)

    module Open {Γ} (s : G.Tel Γ) (c : K) where
      open Physical.Open s c using (Origin; wire; key; address; Payload; packet; packets; text; paid-scope; seal; module Front; read-end)

      other : (o : Origin) → Receipt.Receipt s (wire o) → Origin
      other o h = seal (Receipt.reopen s (wire o) h) (paid-scope o)

      -- The new program has its own derivations for the normalized wire.
      -- Pattern matching here witnesses equality of its first written key
      -- with the independently computed normal key of the source.
      reopened : (o : Origin) → Receipt.Receipt s (wire o) → Payload (place (address o i1))
      reopened o@(seal (Q.finish (O.ask (O.pay k u _ _) r)) e) h = packet (other o h)
      reopened o@(seal (Q.followed (O.ask (O.pay k u _ _) r) t) e) h = packet (other o h)

      private
        run-packet : (v : G.Valid s) (o : Origin) (h : Receipt.Receipt s (wire o)) →
          PathP (λ i → Payload (place (D.normalization (key o) (fst (paid-scope o)) i)))
            (packet o) (reopened o h)
        run-packet v o@(seal src@(Q.finish (O.ask (O.pay k u _ _) r)) e) ((h , h′) , rest) i =
          Front.encode {k = D.normalization k (fst e) i} {p = Read.same v src ((h , h′) , rest) e c i} (_ , _ , refl)
        run-packet v o@(seal src@(Q.followed (O.ask (O.pay k u _ _) r) t) e) (((h , h′) , b) , rest) i =
          Front.encode {k = D.normalization k (fst e) i} {p = Read.same v src (((h , h′) , b) , rest) e c i} (_ , _ , refl)

      -- The transported payload at the Archive.Resume join agrees with
      -- a fresh open of the entire wire at its normalized key. This is a
      -- path of warrants, stop functions, and independently callable
      -- continuations over that specified clock, for every receiver proof.
      matches : (v : G.Valid s) (o : Origin) (h : Receipt.Receipt s (wire o)) →
        packets o i1 ≡ reopened o h
      matches v o h = read-end o (reopened o h) (run-packet v o h)
