{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRequestArchiveAlignment where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
import Cubical.Data.Empty.Base as Empty
import PureLambdaSoundness as N
import GenerativeTelescope as G
import GenerativeRequestSource as Src
import GenerativeRequestReceiver as Rec
open import GenerativeRequestAlignment using (Edges; edits)
import GenerativeRequestAlignment

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ)
    (F : Key → Type ℓ) (receipt : (k : Key) → (Σ Ticket (Answers k)) ≃ F k) where
  open GenerativeRequestAlignment.Model Key Ticket Answers F receipt using (module C; module M; module Run)

  module Archive (compare : C.Comparison) {Γ} (T : G.Tel Γ) (V X : G.Valid T)
      (f : Src.Request T) (γ : M.I.World (M.E.worlds T))
      (anchor : Key) (A : Key → Type ℓ) (continue : (k : Key) → F k → M.P.Program A k) where
    private module Shipment = Rec.Archive V f using (archived; module R)
    module Receiver = Shipment.R using (Decision; Receipt; receive; refutes; accept; refuse)

    -- On acceptance the receiver supplies all four typing derivations.
    -- Its completeness theorem eliminates rejection of an authored frame.
    private
      successful : Receiver.Decision → Receiver.Receipt
      successful (Receiver.accept p) = p
      successful (Receiver.refuse r) = Empty.rec (Receiver.refutes r Shipment.archived)
    opened = successful (Receiver.receive X)
    g = Receiver.Receipt.request opened
    private module U = Src.Request f
    edges : Edges f g
    edges = edits (N.normalizes U.key) (N.normalizes U.permit) (N.normalizes U.destination) (N.normalizes U.callback)
    module Applied = Run compare T V X f g edges γ anchor A continue using (module Left; module Right; dispatch; key-path)

    -- Exact dispatch produced at the archive end of the sender's saved
    -- normalization path and the receiver's start, for any resident continuation.
    reopened : Applied.Left.dispatch i1 ≡ Applied.Right.dispatch i0
    reopened = sym (fromPathP {A = λ i → M.R.Payload anchor A (Applied.key-path i)}
      {x = Applied.Left.dispatch i0} {y = Applied.Left.dispatch i1} (λ i → Applied.Left.dispatch i))
      ∙ fromPathP Applied.dispatch

    -- A screenshot parked partway through the sender's conversion can
    -- replay only its remaining segment and hand off to the fresh receiver.
    resume : (parked : I) → PathP (λ i → M.R.Payload anchor A (Applied.key-path (parked ∨ i)))
      (Applied.Left.dispatch parked) (Applied.Right.dispatch i0)
    resume parked = (λ i → Applied.Left.dispatch (parked ∨ i)) ▷ reopened

