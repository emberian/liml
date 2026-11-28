{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRequestArchive where

open import Cubical.Foundations.Prelude renaming (I to Interval)
open import Cubical.Foundations.Equiv using (_≃_; fiber)
import PortableClosureArchive
import GenerativeEmbedding
import PureLambdaDenotation
import DependentInterface
import ResidentLanguage
import RequestConversion
import GenerativeRequestMeaning
import GenerativeRequestSource as Source
import GenerativeTelescope as G
import PureLambdaNormal as L

-- Tickets have a serializable arity value and key-specific evidence. The
-- actual resident can represent its reply type by any equivalent family.
module Model {ℓ} (K Ticket : Type ℓ) (Answers : K → Ticket → Type ℓ)
  (F : K → Type ℓ) (receipt : (k : K) → (Σ Ticket (Answers k)) ≃ F k) where
  module E = GenerativeEmbedding.Model K Ticket Answers using (worlds)
  module D = PureLambdaDenotation.Model K Ticket using (Env; eval; subEnv)
  module I = DependentInterface.Model K Ticket using (Context; World; env)
  module P = ResidentLanguage.Machine.P K F (λ _ q → q) using (Program; ret; call; Play; end; value)
  module R where
    module R = RequestConversion.At K F (λ _ q → q) using (request-key)

  module At {Γ} (T : G.Tel Γ) (x : K) (A : K → Type ℓ)
    (continue : (k : K) → F k → P.Program A k) where
    open GenerativeRequestMeaning.Model.At K Ticket Answers F receipt T x A continue public

    module WithOrigin (O : Type ℓ) (origin : O → Origin) where
      module Packed = PortableClosureArchive.Protocol.At K F (λ _ q → q) x A O (λ o i → SourceAt.key-path (origin o) i) (λ o → SourceAt.dispatch (origin o))
      open Packed using (Audit; module C; module Frame) public

      open-source : Frame.Point → Source.Request T
      open-source a = source (origin (fst (C.stamp a)))

      readback : Frame.Point → Source.Request T
      readback a = SourceAt.normalized (origin (fst (C.stamp a)))

      module Archive (o : O) where
        open Packed.Archive o using (at-cut; prefix) public
        module Resume {y} (p : SourceAt.key-path (origin o) i1 ≡ y) where
          open Packed.Archive.Resume o p public
          old-source : open-source Move.arrived ≡ source (origin o)
          old-source = cong (λ z → source (origin z)) old-origin

    open WithOrigin Origin (λ o → o) public

    -- At a host-defined cut, even a cut with a pinned variable, the vat
    -- must supply a preimage in the actual telescope and its tracking path.
    module AtExternal {Δ} (Ω : I.Context Δ) (σ : L.Sub Γ Δ) (δ : I.World Ω)
      (v : G.Valid T) (s : Source.Request T) where
      current = D.subEnv σ (I.env Ω δ)

      load : fiber (I.env (E.worlds T)) current → Origin
      load (γ , tracking) = seal v s γ

      key-tracks : (r : fiber (I.env (E.worlds T)) current) →
        SourceAt.key (load r) ≡ D.eval (Source.Request.key s) current
      key-tracks r = cong (D.eval (Source.Request.key s)) (snd r)

      route : (r : fiber (I.env (E.worlds T)) current) →
        SourceAt.key-path (load r) i1 ≡ D.eval (Source.Request.key s) current
      route r = sym (SourceAt.key-path (load r)) ∙ key-tracks r

      close : (r : fiber (I.env (E.worlds T)) current) →
        Frame.Paused (Archive.at-cut (load r) i1) (Archive.Resume.whole (load r) (route r))
      close r = Archive.Resume.parked (load r) (route r)
