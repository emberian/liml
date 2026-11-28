{-# OPTIONS --cubical --safe --guardedness #-}
module ScopedOperationDelegation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit.Base using (tt*)
import PureLambdaNormal as L
import ResidentProtocol as RP
import ScopedOperation as O
import ScopedOperationFormation as Formation
import ScopedOperationSource as Lex

module Instance {ℓ} (S : RP.Signature ℓ ℓ ℓ) (Ticket : Type ℓ)
  (Answers : RP.Signature.World S → Ticket → Type ℓ) where
  module A = Formation.Author S Ticket Answers
  open A using (W; module Lang; module I)

  TicketAt : W → Type ℓ
  TicketAt z = Σ Ticket (Answers z)

  -- A request names a key. The responder selects a destination and returns
  -- that destination's ticket for the request, together with its evidence.
  module At {Γ} (Ω : I.Context Γ) (mount : W → I.World Ω)
    (Issue : (requested destination : W) → Type ℓ)
    (issued : (requested destination : W) → Issue requested destination → TicketAt destination) where

    Inputs = I.extend Ω (Lang.Name Ω)
    private module Input = Lang.Signature Inputs
    Replies = I.extend Inputs Input.Packet
    private module Here = Lang.Signature Replies

    private
      packet = I.newest {Ω = Inputs} Input.Packet
      packet-expr : Lang.Expr Replies Here.Packet packet
      packet-expr = Lang.top {Ω = Inputs} Input.packet

      key = I.first {Ω = Replies} {A = Lang.Name Replies} {B = Here.AtKey} packet
      ticket = I.second {Ω = Replies} {A = Lang.Name Replies} {B = Here.AtKey} packet
      key-expr = Lang.first {A = Lang.Name Replies} {B = Here.AtKey} Lang.name packet-expr
      ticket-expr = Lang.second {A = Lang.Name Replies} {B = Here.AtKey} Lang.name Here.answer-form packet-expr

      bundle = I.pack {Ω = Replies} {A = Lang.Name Replies} {B = Here.AtKey} key ticket
      bundle-expr = Lang.pair {A = Lang.Name Replies} {B = Here.AtKey} Here.answer-form key-expr ticket-expr

    spec : A.Interface Ω
    A.Interface.input spec = L.key
    A.Interface.output spec = L.key L.⊗ L.ticket
    A.Interface.Arg spec = Lang.Name Ω
    A.Interface.form-arg spec = Lang.name
    A.Interface.Reply spec = Input.Packet
    A.Interface.form-reply spec = Input.packet
    A.Interface.destination spec = I.first {Ω = Replies} {A = Lang.Name Replies} {B = Here.AtKey} bundle
    A.Interface.form-destination spec = Lang.first {A = Lang.Name Replies} {B = Here.AtKey} Lang.name bundle-expr

    module T = A.Telescope mount spec
    private module N = A.N.At Replies (Lang.Name Replies)

    -- Projection of the rebuilt packet contracts. The open projection
    -- from the as-yet-unknown reply remains in the written normal form.
    destination-normal : fst (N.normalize (A.Interface.destination spec)) ≡
      L.atomK (L.firstN (L.head L.vz))
    destination-normal = refl

    selected : ∀ w (x : T.Arg w) → T.Reply w x → W
    selected w x r = fst (fst r)

    computes : T.start ≡ selected
    computes = refl

    receipt : ∀ w (x : T.Arg w) (r : T.Reply w x) → TicketAt (selected w x r)
    receipt w x r = snd (fst r) , snd (snd r)

    contract : T.Contract T.start
    contract w x r z p = Σ[ h ∈ Issue (fst x) z ] subst TicketAt p (receipt w x r) ≡ issued (fst x) z h

    module Formed = T.Formed contract

    law-at : ∀ w (x : T.Arg w) (r : T.Reply w x) z (p : T.normal w x r ≡ z) →
      O.Operation.Law Formed.normalized w x r z p ≡
        (Σ[ h ∈ Issue (fst x) z ]
         subst TicketAt ((λ i → T.readback i w x r) ∙ p) (receipt w x r) ≡ issued (fst x) z h)
    law-at = Formed.law-at

    -- An issue at any chosen destination suffices to construct a reply.
    answer : (w : W) (x : T.Arg w) (chosen : W) → Issue (fst x) chosen → O.atEnd Formed.written w x chosen
    answer w x chosen h =
      ((chosen , fst t) , tt* , snd t) , refl , h , substRefl {B = TicketAt} t
      where t = issued (fst x) chosen h

    -- The underlying source chooses the endpoint by actually reaching it.
    -- Its particular issuance witness is retained in the public contract.
    method : ((w requested : W) → Lex.Source S (Issue requested) w) → Lex.Declaration.Method S Formed.written
    method issue w x = Lex.bind (issue w (fst x)) (λ z h → Lex.pure (answer w x z h))
