{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSliceGuardSource where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; false≢true)
open import Cubical.Data.Unit.Base using (Unit; tt; Unit*; tt*)
import PureLambdaSyntax as L
import GenerativeAnnotation as N
import GenerativeAnnotatedScope as C
import GenerativeAnnotatedRequest as A
import GenerativeRequestGate as Gate
import GenerativeRequestSlice as Slice
import GenerativeSupportMask as Mask

-- Slots in written order: request address, issued receipt, guard address,
-- guard receipt. The packet's ignored lambda mentions the guard address
-- in its domain; its body and callback never use the guard receipt.
keys = C.snocC (C.snocC (C.snocC C.rootC N.nameC) (N.replyC (N.varC L.vz))) N.nameC
cut = C.snocC keys (N.replyC (N.varC L.vz))

well : C.Well cut
well = (((tt , tt) , tt) , tt) , tt

ambient = L.∅ L.▻ L.key L.▻ L.ticket L.▻ L.key L.▻ L.ticket

private
  guard : N.ExprCode ambient L.key
  guard = N.varC (L.vs L.vz)
  guard-arrow = N.piC (N.replyC guard) N.nameC
  return-old : ∀ {a} → N.ExprCode (ambient L.▻ a) L.key
  return-old = N.varC (L.vs (L.vs (L.vs (L.vs L.vz))))

request : A.Operands _
request = A.frame (N.appC (N.lamC guard-arrow return-old) (N.lamC (N.replyC guard) return-old))
  (N.varC (L.vs (L.vs L.vz))) return-old (N.varC L.vz)

module Job = Slice.Compile cut request
module GateAt = A.At (C.scope cut) (C.valid cut well) request

admitted : GateAt.grade GateAt.receive ≡ Gate.ready
admitted = refl

visible-mask = Mask.mark {Γ = L.∅ L.▻ L.key L.▻ L.ticket L.▻ L.key} {a = L.ticket}
  (Mask.mark (Mask.mark (Mask.mark Mask.nil true) true) true) false

guard-slot-culled : Job.mask ≡ visible-mask
guard-slot-culled = refl
