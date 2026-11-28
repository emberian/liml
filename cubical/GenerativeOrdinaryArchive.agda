{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeOrdinaryArchive where

open import Cubical.Foundations.Prelude renaming (I to Interval)
open import Cubical.Foundations.Equiv using (_≃_)
import PureLambdaSyntax as L
import PureLambdaDenotation
import GenerativeOrdinaryOpening
import AuthoredNormalizationPath
import PortableClosureArchive

-- An authored language supplies its key syntax, a paid environment and
-- its ordinary head. This module stores the complete source and uses the
-- very same resident protocol for all subsequent method or demand steps.
module Model {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module H = GenerativeOrdinaryOpening.Model Addr K T Answers using (module Ports; module Installed)
  private module Law = AuthoredNormalizationPath.Model K T using (route; agrees)
  private module D = PureLambdaDenotation.Model K T using (Env; eval; normalization)

  module Installed (table : H.Ports.M.Installation) where
    module Out = H.Ports.Installed table using (From; To; F; compile; module P; module R)
    private module Projection = H.Installed table using (module At)
    open H.Ports using (place)

    module Store {Γ} (c : K) {Code Wire : Type} (write : Code → Wire)
      (name : Code → L.Term Γ L.key) (Env : Type ℓ) (env : Env → D.Env Γ)
      (run : Code → Env → Out.From c)
      (issue : (b : Code) (e : Env) → Projection.At.AtKey c (D.eval (name b) (env e)) (run b e)) where

      module Front = Projection.At c using (Payload; AtKey; encode; apply; enact-key; plays-at-key; pinned)
      open Front public using (Payload)

      record Origin : Type ℓ where
        constructor seal
        field
          text : Code
          paid-scope : Env
      open Origin public

      wire : Origin → Wire
      wire o = write (text o)
      key : Origin → L.Term Γ L.key
      key o = name (text o)
      address : Origin → Interval → K
      address o i = Law.route (key o) (env (paid-scope o)) i

      program : Origin → Out.From c
      program o = run (text o) (paid-scope o)
      resident : Origin → Out.To (place c)
      resident o = Out.compile (program o)

      issued : (o : Origin) → Front.AtKey (address o i0) (program o)
      issued o = issue (text o) (paid-scope o)
      -- Identify *every* way of factoring the archived program as an
      -- ordinary call at a specified port. At its own port this entire
      -- space is the loop space of the key, preserving clock monodromy.
      openings : (o : Origin) (k : K) → Front.AtKey k (program o) ≃ (address o i0 ≡ k)
      openings o k = Front.pinned (issued o) k

      packet : (o : Origin) → Payload (place (address o i0))
      packet o = Front.encode (issued o)
      enacted : (o : Origin) → Front.apply (packet o) ≡ resident o
      enacted o = Front.enact-key (issued o)
      source-plays : (o : Origin) → Out.P.Play (program o) ≃ Out.R.Play (Front.apply (packet o))
      source-plays o = Front.plays-at-key (issued o)
      packets : (o : Origin) (i : Interval) → Payload (place (address o i))
      packets o i = transport-filler (λ j → Payload (place (address o j))) (packet o) i

      -- Any source readback through the authored normalization key yields
      -- the same paid payload as transporting the captured packet itself.
      read-end : (o : Origin) (end : Payload (place (address o i1))) →
        PathP (λ i → Payload (place (D.normalization (key o) (env (paid-scope o)) i))) (packet o) end →
        packets o i1 ≡ end
      read-end o end path = fromPathP (subst
        (λ p → PathP (λ i → Payload (place (p i))) (packet o) end)
        (Law.agrees (key o) (env (paid-scope o))) path)

      private
        module Saved = PortableClosureArchive.Protocol.At H.Ports.Port Out.F H.Ports.gate
          (place c) (λ _ → H.Ports.M.Paid) Origin (λ o i → place (address o i)) packets

      module Capture (o : Origin) where
        open Saved.Archive o using (at-cut; prefix) public
        module Resume {y : K} (clock : address o i1 ≡ y) where
          private module Home = Saved.Archive.Resume o (cong place clock)
          open Home using (whole; parked; exact-clock; old-origin) public
          arrived = Home.Move.arrived
          Route = Saved.Frame.Trip (at-cut i0) arrived

          old-wire : wire (fst (Saved.C.stamp arrived)) ≡ wire o
          old-wire = cong wire old-origin

          module Report {v} (Fact : (a : Saved.Frame.Point) (r : Saved.C.reply a) →
                                      Out.R.Play (Saved.C.callback a r) → Type v) where
            open Home.Report Fact using (restore; in-stages) public

          -- A fresh verification can produce a different presentation of
          -- the middle packet. Move that packet by the supplied clock and
          -- compare it with the executed retarget of the archived source.
          landed : Payload (place y)
          landed = snd arrived .fst

          module Fresh (checked : Payload (place (address o i1))) (agrees : packets o i1 ≡ checked) where
            reissued : Payload (place y)
            reissued = subst (λ k → Payload (place k)) clock checked

            at-new-cut : reissued ≡ landed
            at-new-cut = cong (subst (λ k → Payload (place k)) clock) (sym agrees) ∙
              fromPathP Home.Move.packet-line

            module Evidence {v} (Fact : (q : H.Ports.Port) (p : Payload q) (r : Out.F q) →
                                    Out.R.Play (p .snd .snd r) → Type v) where
              ReportAt : (q : H.Ports.Port) → Payload q → Type (ℓ-max ℓ v)
              ReportAt q p = Σ[ r ∈ Out.F q ] Σ[ t ∈ Out.R.Play (p .snd .snd r) ] Fact q p r t

              private
                module Back = Report (λ a r t → Fact (fst a) (snd a .fst) r t)

              restore : ReportAt (place y) reissued → ReportAt (place (address o i0)) (packet o)
              restore r = Back.restore (subst (ReportAt (place y)) at-new-cut r)
