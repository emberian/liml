{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGroundSelectors where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Empty.Base using (⊥; rec)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Nat.Base using (ℕ)
open import PureLambdaDiscrete using (varIndex; varIndex-inj)
import PureLambdaNormal as L
import PureLambdaDenotation
import PureLambdaSoundness as Normalize
import GenerativeReadback as Read
import GenerativeTelescope as G
import GenerativeRequestSource as Source
import GenerativeRequestReceiver as Receiver

-- Only the supplied environment is restricted. Written programs may
-- introduce, pass and reduce arbitrary functions and dependent pairs.
data Ground : L.Ctx → Type where
  emptyG : Ground L.∅
  keyG : ∀ {Γ} → Ground Γ → Ground (Γ L.▻ L.key)
  ticketG : ∀ {Γ} → Ground Γ → Ground (Γ L.▻ L.ticket)

private
  data Atom : L.Ty → Type where
    name : Atom L.key
    reply : Atom L.ticket

  bound : ∀ {Γ a} → Ground Γ → L.Var Γ a → Atom a
  bound emptyG ()
  bound (keyG g) L.vz = name
  bound (keyG g) (L.vs v) = bound g v
  bound (ticketG g) L.vz = reply
  bound (ticketG g) (L.vs v) = bound g v

  no-function : ∀ {a b} → Atom (a L.⇒ b) → ⊥
  no-function ()
  no-product : ∀ {a b} → Atom (a L.⊗ b) → ⊥
  no-product ()

  -- A neutral elimination would need a function or product at its head.
  spine : ∀ {Γ a} → Ground Γ → (n : L.Ne Γ a) → Σ[ v ∈ L.Var Γ a ] (n ≡ L.head v)
  spine g (L.head v) = v , refl
  spine g (f L.· x) = rec (no-function (bound g (fst (spine g f))))
  spine g (L.firstN p) = rec (no-product (bound g (fst (spine g p))))
  spine g (L.secondN p) = rec (no-product (bound g (fst (spine g p))))

  name-view : ∀ {Γ} → Ground Γ → (n : L.Nf Γ L.key) →
    Σ[ v ∈ L.Var Γ L.key ] (n ≡ L.atomK (L.head v))
  name-view g (L.atomK n) = fst (spine g n) , cong L.atomK (snd (spine g n))

  reply-view : ∀ {Γ} → Ground Γ → (n : L.Nf Γ L.ticket) →
    Σ[ v ∈ L.Var Γ L.ticket ] (n ≡ L.atomT (L.head v))
  reply-view g (L.atomT n) = fst (spine g n) , cong L.atomT (snd (spine g n))

key-slot : ∀ {Γ} → Ground Γ → L.Term Γ L.key → L.Var Γ L.key
key-slot g t = fst (name-view g (L.nf t))

ticket-slot : ∀ {Γ} → Ground Γ → L.Term Γ L.ticket → L.Var Γ L.ticket
ticket-slot g t = fst (reply-view g (L.nf t))

key-normal : ∀ {Γ} (g : Ground Γ) (t : L.Term Γ L.key) →
  L.embed (L.nf t) ≡ L.var (key-slot g t)
key-normal g t = cong L.embed (snd (name-view g (L.nf t)))

ticket-normal : ∀ {Γ} (g : Ground Γ) (t : L.Term Γ L.ticket) →
  L.embed (L.nf t) ≡ L.var (ticket-slot g t)
ticket-normal g t = cong L.embed (snd (reply-view g (L.nf t)))

key-eq : ∀ {Γ} (g : Ground Γ) (t : L.Term Γ L.key) → t L.≈ L.var (key-slot g t)
key-eq g t = subst (t L.≈_) (key-normal g t) (Normalize.normalizes t)

ticket-eq : ∀ {Γ} (g : Ground Γ) (t : L.Term Γ L.ticket) → t L.≈ L.var (ticket-slot g t)
ticket-eq g t = subst (t L.≈_) (ticket-normal g t) (Normalize.normalizes t)

ticket-readback : ∀ {Γ} {T : G.Tel Γ} {A : G.Ty Γ L.ticket} {u : L.Term Γ L.ticket}
  (g : Ground Γ) → G.Valid T → G.Has T A u → G.Has T A (L.var (ticket-slot g u))
ticket-readback {T = T} {A} {u} g V h =
  subst (G.Has T A) (ticket-normal g u) (Read.readback V h)

-- Reading keys at their own variable positions separates two written
-- binders even if a chosen receiving world aliases their physical keys.
private
  module Labels = PureLambdaDenotation.Model ℕ ℕ

  label : (a : L.Ty) → ℕ → Labels.Val a
  label L.key n = n
  label L.ticket n = n
  label (a L.⇒ b) n _ = label b n
  label (a L.⊗ b) n = label a n , label b n

  positions : ∀ {Γ} → Labels.Env Γ
  positions {A = a} v = label a (varIndex v)

key-unique : ∀ {Γ} (v w : L.Var Γ L.key) → L.var v L.≈ L.var w → v ≡ w
key-unique v w e = varIndex-inj (Labels.sound e positions)

-- The incoming reply is the newest slot in both suspended operands.
-- In particular, it cannot itself be a destination (a name).
record Slots (Γ : L.Ctx) : Type where
  constructor slots
  field
    key : L.Var Γ L.key
    permit : L.Var Γ L.ticket
    destination : L.Var (Γ L.▻ L.ticket) L.key
    callback : L.Var (Γ L.▻ L.ticket) L.ticket

words : ∀ {Γ} → Slots Γ → List ℕ
words (slots k w d c) = varIndex k ∷ varIndex w ∷ varIndex d ∷ varIndex c ∷ []

expand : ∀ {Γ} → Slots Γ → Receiver.Operands Γ
expand (slots k w d c) = Receiver.frame (L.atomK (L.head k)) (L.atomT (L.head w))
  (L.atomK (L.head d)) (L.atomT (L.head c))

compress : ∀ {Γ} → Ground Γ → Receiver.Operands Γ → Slots Γ
compress g (Receiver.frame k w d c) = slots (fst (name-view g k)) (fst (reply-view g w))
  (fst (name-view (ticketG g) d)) (fst (reply-view (ticketG g) c))

recover : ∀ {Γ} (g : Ground Γ) (p : Receiver.Operands Γ) → p ≡ expand (compress g p)
recover g (Receiver.frame k w d c) i = Receiver.frame (snd (name-view g k) i) (snd (reply-view g w) i)
  (snd (name-view (ticketG g) d) i) (snd (reply-view (ticketG g) c) i)

operand-equivalence : ∀ {Γ} → Ground Γ → Receiver.Operands Γ ≃ Slots Γ
operand-equivalence g = isoToEquiv (iso (compress g) expand (λ { (slots k w d c) → refl })
  (λ p → sym (recover g p)))

operands : ∀ {Γ} {T : G.Tel Γ} → Source.Request T → Receiver.Operands Γ
operands f = Receiver.frame (L.nf key) (L.nf permit) (L.nf destination) (L.nf callback)
  where open Source.Request f

lower : ∀ {Γ} {T : G.Tel Γ} → Ground Γ → Source.Request T → Slots Γ
lower g f = compress g (operands f)

module Admitted {Γ} {T : G.Tel Γ} (g : Ground Γ) (V : G.Valid T) (f : Source.Request T) where
  private module Before = Receiver.Archive V f
  module After = Receiver.At T (expand (lower g f))

  receipt : After.Receipt
  receipt = subst (λ d → Receiver.At.Receipt T d) (recover g (operands f)) Before.archived

  reopens : Receiver.status (After.receive V) ≡ Receiver.ready
  reopens = After.complete (After.receive V) receipt

module Model {ℓ} (K Ticket : Type ℓ) where
  module D = PureLambdaDenotation.Model K Ticket

  key-read : ∀ {Γ} (g : Ground Γ) (t : L.Term Γ L.key) (ρ : D.Env Γ) →
    D.eval t ρ ≡ ρ (key-slot g t)
  key-read g t ρ = D.normalization t ρ ∙ cong (λ u → D.eval u ρ) (key-normal g t)

  ticket-read : ∀ {Γ} (g : Ground Γ) (t : L.Term Γ L.ticket) (ρ : D.Env Γ) →
    D.eval t ρ ≡ ρ (ticket-slot g t)
  ticket-read g t ρ = D.normalization t ρ ∙ cong (λ u → D.eval u ρ) (ticket-normal g t)

  module SourceAt {Γ} {T : G.Tel Γ} (g : Ground Γ) (f : Source.Request T) (ρ : D.Env Γ) where
    private module S = Source.Request f
    private module N = Slots (lower g f)

    key-agrees : D.eval S.key ρ ≡ ρ N.key
    key-agrees = key-read g S.key ρ

    permit-agrees : D.eval S.permit ρ ≡ ρ N.permit
    permit-agrees = ticket-read g S.permit ρ

    destination-agrees : (v : Ticket) → D.eval S.destination (D.extend ρ v) ≡ D.extend ρ v N.destination
    destination-agrees v = key-read (ticketG g) S.destination (D.extend ρ v)

    callback-agrees : (v : Ticket) → D.eval S.callback (D.extend ρ v) ≡ D.extend ρ v N.callback
    callback-agrees v = ticket-read (ticketG g) S.callback (D.extend ρ v)

-- Closing a request here means supplying its environment. An empty
-- source scope has no name constant from which any request could be sent.
no-empty-request : Source.Request G.root → ⊥
no-empty-request f = impossible (Slots.key (lower emptyG f))
  where
  impossible : L.Var L.∅ L.key → ⊥
  impossible ()
