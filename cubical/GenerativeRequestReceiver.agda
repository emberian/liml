{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRequestReceiver where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Empty.Base using (⊥; rec)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import PureLambdaNormal as L
open import GenerativeTelescope
import GenerativeNormalCheck as N
import GenerativeRequestSource as S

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

  record Receipt : Type where
    constructor checked
    field
      checked-key : KeyOK
      checked-permit : WarrantOK
      checked-destination : DestinationOK
      checked-callback : CallbackOK

    request : S.Request T
    request = S.ask (L.embed key) (L.embed permit) checked-key checked-permit
      (L.embed destination) (L.embed callback) checked-destination checked-callback

  -- A refusal specifies the first offending operand and certifies the
  -- successful prefix, which may be reused by a paused receiver.
  data Refusal : Type where
    bad-key : (KeyOK → ⊥) → Refusal
    bad-permit : KeyOK → (WarrantOK → ⊥) → Refusal
    bad-destination : KeyOK → WarrantOK → (DestinationOK → ⊥) → Refusal
    bad-callback : KeyOK → WarrantOK → DestinationOK → (CallbackOK → ⊥) → Refusal

  refutes : Refusal → Receipt → ⊥
  refutes (bad-key no-key) = λ r → no-key (Receipt.checked-key r)
  refutes (bad-permit _ no-permit) = λ r → no-permit (Receipt.checked-permit r)
  refutes (bad-destination _ _ no-destination) = λ r → no-destination (Receipt.checked-destination r)
  refutes (bad-callback _ _ _ no-callback) = λ r → no-callback (Receipt.checked-callback r)

  data Decision : Type where
    accept : Receipt → Decision
    refuse : Refusal → Decision

  receive : Valid T → Decision
  receive V with N.check V nameF key
  ... | no r = refuse (bad-key r)
  ... | yes k with N.check V (replyF k) permit
  ...   | no r = refuse (bad-permit k r)
  ...   | yes p with N.check (snocV V (replyF k)) nameF destination
  ...     | no r = refuse (bad-destination k p r)
  ...     | yes h with N.check (snocV V (replyF k)) (replyF h) callback
  ...       | no r = refuse (bad-callback k p h r)
  ...       | yes c = accept (checked k p h c)

  decides : Valid T → Dec Receipt
  decides V with receive V
  ... | accept r = yes r
  ... | refuse e = no (refutes e)

data Status : Type where ready key-error permit-error destination-error callback-error : Status

status : ∀ {T : Tel Γ} {d} → At.Decision T d → Status
status (At.accept _) = ready
status (At.refuse (At.bad-key _)) = key-error
status (At.refuse (At.bad-permit _ _)) = permit-error
status (At.refuse (At.bad-destination _ _ _)) = destination-error
status (At.refuse (At.bad-callback _ _ _ _)) = callback-error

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
