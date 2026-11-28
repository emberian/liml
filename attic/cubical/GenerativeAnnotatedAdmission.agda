{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeAnnotatedAdmission where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty.Base using (⊥; rec)
open import Cubical.Data.Unit.Base using (Unit; tt)
import PureLambdaNormal as L
import GenerativeTelescope as T
open import GenerativeAnnotation
import GenerativeAnnotatedRequest as Raw
import GenerativeRequestGate as Gate
import GenerativeRequestReceiver as N
import GenerativeRequestAdmission as Scope
import GenerativeRequestSource as S

open Scope using (Γ; cut; valid)

origin sibling : ExprCode Γ L.key
origin = varC (L.vs (L.vs L.vz))
sibling = varC (L.vs L.vz)

-- The key redex discards a ticket. Its binder still declares *whose*
-- ticket is required at this call. A bad operand is visible at ingress
-- even when the whole frame erases to exactly the same ML term.
wire : ExprCode Γ L.key → Raw.Operands Γ
wire declared = Raw.frame
  (appC (lamC (replyC declared) (varC (L.vs (L.vs (L.vs L.vz))))) (varC L.vz))
  (varC L.vz) (varC (L.vs (L.vs (L.vs L.vz)))) (varC L.vz)

module Licensed = Raw.At cut valid (wire origin)
module Foreign = Raw.At cut valid (wire sibling)
read = Raw.Operands.normal-wire

admitted : Licensed.grade Licensed.receive ≡ Gate.ready
admitted = refl

refused : Foreign.grade Foreign.receive ≡ Gate.key-error
refused = refl

same-erasure : term (Raw.Operands.key (wire origin)) ≡ term (Raw.Operands.key (wire sibling))
same-erasure = refl

same-normal : read (wire sibling) ≡ read (wire origin)
same-normal = refl

normal-alone-admits : N.status (N.At.receive cut (read (wire sibling)) valid) ≡ Gate.ready
normal-alone-admits = refl

-- Extract the computed proof rather than attaching a hand-typed source.
private
  Success : Licensed.Decision → Type
  Success (Licensed.accept _) = Unit
  Success (Licensed.refuse _) = ⊥

  extract : (d : Licensed.Decision) → Success d → Licensed.Receipt
  extract (Licensed.accept r) _ = r
  extract (Licensed.refuse _) ()

receipt : Licensed.Receipt
receipt = extract Licensed.receive tt

key-at-seal : S.Request.key (Licensed.Receipt.request receipt) ≡ term (Raw.Operands.key (wire origin))
key-at-seal = refl
