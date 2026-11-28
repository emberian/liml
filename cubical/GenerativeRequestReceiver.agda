{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRequestReceiver where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Empty.Base using (rec)
open import Cubical.Relation.Nullary using (Dec)
import PureLambdaNormal as L
open import GenerativeTelescope
import GenerativeNormalCheck as N
import GenerativeRequestSource as S
import GenerativeRequestGate as Gate
open Gate public using (Status; ready; key-error; permit-error; destination-error; callback-error)

-- The receiver supplies the telescope. Only the four scoped, arity-indexed
-- normal operands cross the interface; a sender's typing trees are optional.
record Operands (Γ : L.Ctx) : Type where
  constructor frame
  field
    key : L.Nf Γ L.key
    permit : L.Nf Γ L.ticket
    destination : L.Nf (Γ L.▻ L.ticket) L.key
    callback : L.Nf (Γ L.▻ L.ticket) L.ticket

private variable
  Γ : L.Ctx

module At (T : Tel Γ) (d : Operands Γ) where
  open Operands d
  Next = snoc T (reply (L.embed key))
  KeyOK = Has T name (L.embed key)
  WarrantOK = Has T (reply (L.embed key)) (L.embed permit)
  DestinationOK = Has Next name (L.embed destination)
  CallbackOK = Has Next (reply (L.embed destination)) (L.embed callback)

  module Check = Gate.Gate KeyOK WarrantOK DestinationOK CallbackOK (S.Request T)
    (λ k p h c → S.ask (L.embed key) (L.embed permit) k p (L.embed destination) (L.embed callback) h c)
  open Check public

  receive : Valid T → Decision
  receive V = admit (N.check V nameF key)
    (λ k → N.check V (replyF k) permit)
    (λ k _ → N.check (snocV V (replyF k)) nameF destination)
    (λ k _ h → N.check (snocV V (replyF k)) (replyF h) callback)

  decides : Valid T → Dec Receipt
  decides V = decision (receive V)

status : ∀ {K W D C R} {ask : K → W → D → C → R} → Gate.Gate.Decision K W D C R ask → Status
status = Gate.Gate.grade _ _ _ _ _ _

module Archive {T : Tel Γ} (valid : Valid T) (f : S.Request T) where
  open S.Request f
  wire = frame (L.nf key) (L.nf permit) (L.nf destination) (L.nf callback)
  module R = At T wire
  module Out = S.Request (S.Readback.emit valid f)

  archived : R.Receipt
  archived = R.checked Out.key-typed Out.permit-typed Out.destination-typed Out.callback-typed

  -- Every normalized authored archive can be reopened without the
  -- archived typing trees and with the same four written programs.
  reopens : status (R.receive valid) ≡ ready
  reopens with R.receive valid
  ... | R.accept _ = refl
  ... | R.refuse d = rec (R.refutes d archived)
