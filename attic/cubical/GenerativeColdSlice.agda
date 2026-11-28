{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeColdSlice where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import GenerativeWireImage as Cold
import GenerativeWireRequest as R
import GenerativeWireScope as W
import GenerativeRequestSlice as Slice
import GenerativeSupportMask as Mask
import GenerativeFreshAdmission as Fresh
import GenerativeAnnotatedScope as C
import GenerativeAnnotatedRequest as A

-- Scope and syntax must parse before the receiver can cull them. A
-- well-scoped but wrongly licensed callback can still be sliced exactly.
record Parsed (im : Cold.Image) : Type where
  constructor parsed
  field
    scope : C.ScopeCode (Cold.Image.spine im)
    scope-exact : W.emitScope scope ≡ Cold.Image.declarations im
    well : C.Well scope
    operands : A.Operands (Cold.Image.spine im)
    body-exact : R.emit operands ≡ Cold.Image.code im
  valid = C.valid scope well
  module At = A.At (C.scope scope) valid operands

  seal : At.Receipt → Cold.Origin im
  seal r = Cold.origin scope scope-exact well operands body-exact
    (Cold.Fields.read (C.scope scope) operands valid r)

  reread : Cold.Origin im → At.Receipt
  reread (Cold.origin other p _ d q paid) =
    Cold.Fields.seal (C.scope scope) operands valid
      (transport (λ i → Cold.Fields.Good (C.scope (on-scope i)) (on-source i)) paid)
    where
    on-scope = W.uniqueScope other scope (p ∙ sym scope-exact)
    on-source = R.unique {x = d} {y = operands} (q ∙ sym body-exact)

parse : (im : Cold.Image) → Dec (Parsed im)
parse (Cold.image Γ xs w) with W.scopeAt Γ xs
... | no bad = no (λ r → bad (Parsed.scope r , Parsed.scope-exact r , Parsed.well r))
... | yes (s , p , v) with R.Parser.read Γ w
...   | R.Parser.malformed f bad = no (λ r → bad (Parsed.operands r , Parsed.body-exact r))
...   | R.Parser.parsed d q = yes (parsed s p v d q)

module Cull (im : Cold.Image) (p : Parsed im) where
  module Input = Parsed p
  module Job = Slice.Compile Input.scope Input.operands
  module Check = Job.At Input.well

  image : Cold.Image
  image = Cold.image (Mask.select Job.mask) (W.emitScope Job.scope) (R.emit Job.operands)

  packet : Parsed image
  packet = parsed Job.scope refl (Slice.Scope.survives Job.shortened Input.well) Job.operands refl

  private
    module Map = Fresh.Frame (C.scope Job.scope) (C.scope Input.scope) Check.keep Input.valid
      (Mask.include Job.mask) (Mask.injective Job.mask) (Slice.Scope.reindexes Job.shortened) Job.operands

  compress : Cold.Origin im → Cold.Origin image
  compress o = Parsed.seal packet (Map.behind
    (subst (A.At.Receipt (C.scope Input.scope) Input.valid) (sym Job.complete-source) (Input.reread o)))

  expand : Cold.Origin image → Cold.Origin im
  expand o = Input.seal (subst (A.At.Receipt (C.scope Input.scope) Input.valid) Job.complete-source
    (Map.ahead (Parsed.reread packet o)))

  -- This equality names the specific admission stage, including failures.
  stage : Parsed.At.grade packet (Parsed.At.receive packet) ≡ Input.At.grade Input.At.receive
  stage = Check.grade

  denied : (Cold.Origin im → ⊥) → Cold.Origin image → ⊥
  denied h o = h (expand o)

  -- Source recovery reintroduces the original slot numbers, including
  -- numbers in the hidden type arguments of the parked computation.
  restored : R.emit (Fresh.frame (Mask.include Job.mask) Job.operands) ≡ Cold.Image.code im
  restored = cong R.emit Job.complete-source ∙ Input.body-exact
