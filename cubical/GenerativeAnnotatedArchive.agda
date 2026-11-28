{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeAnnotatedArchive where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Path using (compPathl-cancel)
open import Cubical.Foundations.GroupoidLaws using (symDistr)
open import Cubical.Foundations.Transport using (substComposite; substSubst⁻)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import GenerativeRequestArchive as Machine
import GenerativeAnnotatedRequest as Raw
import GenerativeRequestReceiver as Normal
import GenerativeTelescope as G

module Model {ℓ} (K Ticket : Type ℓ) (Answers : K → Ticket → Type ℓ)
  (F : K → Type ℓ) (receipt : (k : K) → (Σ Ticket (Answers k)) ≃ F k) where
  module M = Machine.Model K Ticket Answers F receipt using (module P; module R; module I; module E; module At)

  module At {Γ} (T : G.Tel Γ) (valid : G.Valid T) (x : K) (A : K → Type ℓ)
    (continue : (k : K) → F k → M.P.Program A k) where
    module Host = M.At T x A continue using (Origin; seal; module SourceAt; module WithOrigin)
    World = M.I.World (M.E.worlds T)
    module Received = Raw.At T valid

    -- The audit retains the original annotations, including those on
    -- arguments that disappear under beta reduction, and their source cut.
    record Stored : Type ℓ where
      constructor store
      field
        wire : Raw.Operands Γ
        license : Received.Receipt wire
        world : World

      origin : Host.Origin
      origin = Host.seal valid (Received.Receipt.request wire license) world
    open Stored

    module Trace = Host.WithOrigin Stored origin using (module Frame; module C; module Archive)
    module C = Trace.C using (stamp; resumed)

    load : (d : Raw.Operands Γ) → World → Received.Refusal d ⊎ Stored
    load d γ with Received.receive d
    ... | Received.accept r = inr (store d r γ)
    ... | Received.refuse e = inl e

    image : Trace.Frame.Point → Stored
    image a = fst (C.stamp a)

    open-wire : Trace.Frame.Point → Raw.Operands Γ
    open-wire a = wire (image a)

    normal-admissible : (a : Trace.Frame.Point) →
      Normal.status (Normal.At.receive T (Raw.Operands.normal-wire (open-wire a)) valid) ≡ Normal.ready
    normal-admissible a = Received.normal-reopens (open-wire a) (license (image a))

    module Park (s : Stored) where
      module Source = Host.SourceAt (origin s) using (key; key-path)
      module Route = Trace.Archive s using (at-cut; prefix; module Resume)

      abstract
        restored : ∀ {y} → Source.key-path i1 ≡ y → Raw.Operands Γ
        restored p = open-wire (Route.Resume.Move.arrived p)

        at-normal : F (Source.key-path i1)
        at-normal = Trace.C.warrant (Route.at-cut i1)

        grant-at : ∀ {y} → Source.key-path i1 ≡ y → F y
        grant-at p = Trace.C.warrant (Route.Resume.Move.arrived p)

        carries-grant : ∀ {y} (p : Source.key-path i1 ≡ y) → grant-at p ≡ subst F p at-normal
        carries-grant p = refl

        -- All four restored raw programs, including the annotation trees,
        -- identify their authored pre-normal forms after an arbitrary retarget.
        restored-wire : ∀ {y} (p : Source.key-path i1 ≡ y) →
          restored p ≡ wire s
        restored-wire p = cong wire (Route.Resume.old-origin p)

        observed : ∀ {y} → Source.key-path i1 ≡ y → Source.key ≡ y
        observed p = cong (M.R.R.request-key x) (C.resumed (Route.Resume.whole p))

        -- Removal of the normalizer's own prefix recovers the external path.
        -- In particular a receiver can distinguish two loops at the same cut.
        residual : ∀ {y} (p : Source.key-path i1 ≡ y) → sym Source.key-path ∙ observed p ≡ p
        residual p = cong (sym Source.key-path ∙_) (Route.Resume.exact-clock p) ∙
          compPathl-cancel (sym Source.key-path) p

        reflects-clock : ∀ {y} (p q : Source.key-path i1 ≡ y) → observed p ≡ observed q → p ≡ q
        reflects-clock p q equality = sym (residual p) ∙ cong (sym Source.key-path ∙_) equality ∙ residual q

        -- Follow an independently supplied answer back to the suspended
        -- callback. Rereading at the parked cut removes only the first leg.
        incoming : ∀ {y} → Source.key-path i1 ≡ y → F y → F Source.key
        incoming p v = Trace.C.ReplyAt.received (Route.Resume.whole p) v

        reread : F Source.key → F (Source.key-path i1)
        reread = subst F Source.key-path

        incoming-at-park : ∀ {y} (p : Source.key-path i1 ≡ y) (v : F y) →
          reread (incoming p v) ≡ subst F (sym p) v
        incoming-at-park p v = cong reread
          (cong (λ e → subst F e v) (symDistr Source.key-path p) ∙
           substComposite F (sym p) (sym Source.key-path) v)
          ∙ substSubst⁻ F Source.key-path (subst F (sym p) v)

      -- These equalities expose the concrete machine fields to clients
      -- without normalizing an entire sealed typing derivation at each use.
      module AtClock {y} (p : Source.key-path i1 ≡ y) where
        private module R = Route.Resume p using (module Move; whole)
        abstract
          wire-at-cut : restored p ≡ open-wire R.Move.arrived
          wire-at-cut = refl

          grant-at-cut : grant-at p ≡ Trace.C.warrant R.Move.arrived
          grant-at-cut = refl

          clock-of-program : observed p ≡ cong (M.R.R.request-key x) (C.resumed R.whole)
          clock-of-program = refl

          delivered-to-program : (v : F y) → incoming p v ≡ Trace.C.ReplyAt.received R.whole v
          delivered-to-program _ = refl
