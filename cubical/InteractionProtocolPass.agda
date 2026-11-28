{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionProtocolPass where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import InteractionMachine
import ResidentProtocol as RP
open RP.Signature

-- A language can extend its registry of private protocols without making
-- Type inhabit itself. Clients keep one public protocol throughout a run.
module Registry {ℓ} (Key : Type ℓ) (private-protocol : Key → RP.Signature ℓ ℓ ℓ)
                (T : RP.Signature ℓ ℓ ℓ) where
  record Package (t : World T) : Type ℓ where
    constructor pack
    field
      key : Key
      world : World (private-protocol key)
      source : Live (private-protocol key) world
      wire : Wire (private-protocol key) T world t
  open Package

  surface : ∀ {t} → Package t → Live T t
  surface p = attach (wire p) (source p)

  advance : ∀ {t} (p : Package t) (a : Answer T t (offer (surface p))) →
            Package (next T t (offer (surface p)) a)
  advance (pack k s m w) a = pack k _ (react m (route w (offer m) a)) (rewire w (offer m) a)

  -- A shipment can be opened at any subsequent prefix. Its own private
  -- language and its derived event history are still available there.
  module Receipt {t} (p : Package t) (h : Cuts.Prefix (surface p)) where
    private module C = Through.Capture
    private evidence = Through.capture (wire p) (source p) h
    received : Cuts.Prefix (source p)
    received = C.received evidence

    residual : Package (Cuts.cut h)
    residual = pack (key p) (Cuts.cut received) (Cuts.resume received) (C.routing evidence)

    reopen : surface residual ≡ Cuts.resume h
    reopen = C.reopen evidence

  Grant : Type (ℓ-suc ℓ)
  Grant = (t : World T) → Command T t → Package t → Type ℓ

  module Vat (G : Grant) where
    interface : RP.Signature ℓ ℓ ℓ
    World interface = World T
    Command interface = Command T
    Answer interface t o = Answer T t o ⊎ (Σ[ p ∈ Package t ] G t o p)
    next interface t o (inl a) = next T t o a
    next interface t o (inr _) = t

    -- Ordinary replies advance the current private machine. A warranted
    -- shipment can replace the private protocol, world, process AND wire.
    mount : ∀ {t} → Package t → Live interface t
    offer (mount p) = offer (surface p)
    react (mount p) (inl a) = mount (advance p a)
    react (mount p) (inr (q , _)) = mount q

    -- A public observer can receive another shipment in the future.
    -- It can observe the whole exposed live behavior of its current
    -- shipment, without having to know which private language it uses.
    listen : ∀ {t} → Live T t → Live interface t
    offer (listen m) = offer m
    react (listen m) (inl a) = listen (react m a)
    react (listen m) (inr (q , _)) = listen (surface q)

    abstraction : ∀ {t} (p : Package t) → mount p ≡ listen (surface p)
    offer (abstraction p i) = offer (surface p)
    react (abstraction p i) (inl a) = abstraction (advance p a) i
    react (abstraction p i) (inr (q , _)) = abstraction q i

    substitute : ∀ {t} (p q : Package t) → surface p ≡ surface q → mount p ≡ mount q
    substitute p q h = abstraction p ∙ cong listen h ∙ sym (abstraction q)

    forget : (t : World T) → Wire interface T t t
    publish (forget _) o = o
    route (forget _) o a = inl a
    rewire (forget _) _ _ = forget _

    ordinary : ∀ {t} (p : Package t) → attach (forget t) (mount p) ≡ surface p
    offer (ordinary p i) = offer (surface p)
    react (ordinary p i) a = ordinary (advance p a) i

    observable : ∀ {t} (p q : Package t) → mount p ≡ mount q → surface p ≡ surface q
    observable {t} p q h = sym (ordinary p) ∙ cong (attach (forget t)) h ∙ ordinary q

  -- Moving to a more restrictive receiver requires a map of warrants
  -- at the actual offer for the exact proposed shipment.
  module Restrict (G H : Grant) (admit : ∀ t o p → H t o p → G t o p) where
    private module A = Vat G
    private module B = Vat H

    policy : (t : World T) → Wire A.interface B.interface t t
    publish (policy _) o = o
    route (policy _) _ (inl a) = inl a
    route (policy t) o (inr (p , g)) = inr (p , admit t o p g)
    rewire (policy _) _ (inl _) = policy _
    rewire (policy _) _ (inr _) = policy _

    move : ∀ {t} (p : Package t) → attach (policy t) (A.mount p) ≡ B.mount p
    offer (move p i) = offer (surface p)
    react (move p i) (inl a) = move (advance p a) i
    react (move p i) (inr (q , _)) = move q i

-- At the same public button a supplier can ship a two-input cell and
-- its active adapter, or ship a button that already embeds the adapter.
-- One receiver can distinguish their origins when authorizing a shipment
-- even though, once installed, their entire public futures agree.
module ButtonShipment where
  open import Cubical.Data.Bool using (Bool; false; true; false≢true)
  open import Cubical.Data.Unit using (Unit; tt)
  open import Cubical.Data.Empty using (⊥)
  import InteractionSocket as S
  private module B = S.Button

  language : Bool → RP.Signature ℓ-zero ℓ-zero ℓ-zero
  language false = B.cell
  language true = B.button

  open Registry Bool language B.button
  cell : Package tt
  cell = pack false tt (B.store false) (B.choose true)
  button : Package tt
  button = pack true tt (surface cell) (direct tt)

  all registered : Grant
  all t o p = Unit
  registered t o p = Package.key p ≡ false

  private module Open = Vat all
  private module Known = Vat registered

  equivalent-at-socket : Open.mount button ≡ Open.mount cell
  equivalent-at-socket = Open.substitute button cell (attach-direct (surface cell))

  receive-other-language : react (Open.mount cell) (inr (button , tt)) ≡ Open.mount button
  receive-other-language = refl

  registered-cell : registered tt (offer (surface cell)) cell
  registered-cell = refl

  refuse-repackaged : registered tt (offer (surface cell)) button → ⊥
  refuse-repackaged grant = false≢true (sym grant)

  -- A receiving policy that checks the private origin cannot be
  -- reconstructed even by inspecting the *entire* public future.
  private-origin-matters :
    (Public : Live B.button tt → Type ℓ-zero) →
    ((p : Package tt) → registered tt false p → Public (surface p)) →
    ((p : Package tt) → Public (surface p) → registered tt false p) → ⊥
  private-origin-matters Public encode decode = refuse-repackaged
    (decode button (subst Public (sym (attach-direct (surface cell))) (encode cell refl)))
