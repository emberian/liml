{-# OPTIONS --cubical --safe --guardedness #-}
module LiteralTransport where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (ua; ua-gluePath)
open import Cubical.Data.Bool.Base using (Bool; true; false; not)
open import Cubical.Data.Bool.Properties using (false≢true; notnot)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import Cubical.Data.Unit.Base using (Unit; tt; Unit*; tt*)
import PresentedImage

module Pres = PresentedImage.At Unit (λ _ → Unit) (λ _ _ → tt)
module M = Pres.M
module S = Pres.Scope M.empty (λ _ → tt) (λ _ → M.Flag)

-- Both ends use the same Boolean result type. The path between the ends
-- comes from the Boolean automorphism and carries true to false.
flipFlag : M.Flag → M.Flag
flipFlag (lift b) = lift (not b)

flip-twice : (b : M.Flag) → flipFlag (flipFlag b) ≡ b
flip-twice (lift b) = cong lift (notnot b)

flipEquiv : M.Flag ≃ M.Flag
flipEquiv = isoToEquiv (iso flipFlag flipFlag flip-twice flip-twice)

value-along : PathP (λ i → ua flipEquiv i) (lift true) (lift false)
value-along = ua-gluePath flipEquiv refl

syntax-along : I → Type₁
syntax-along i = M.Tm (Unit* {ℓ-zero}) (λ _ → ua flipEquiv i) (λ _ → value-along i)

carried : S.Guard (λ _ → lift false)
carried = transport (λ i → syntax-along i) M.trueT

carry-path : PathP syntax-along M.trueT carried
carry-path = transport-filler (λ i → syntax-along i) M.trueT

-- Any observation defined uniformly over the result type and semantic
-- section stays constant on this path. A raw constructor tag is one such
-- observation. A semantic evaluator restricted to Flag is not uniform.
unchanged : ∀ {u} {D : Type u}
  (tag : ∀ {G B t} → M.Tm G B t → D) → tag carried ≡ tag (M.trueT {G = Unit*})
unchanged tag i = tag (carry-path (~ i))

yes no : S.Raw
yes = M.finish M.trueT
no = M.finish M.falseT

example : S.Raw
example = S.branch carried yes no

outcome : M.P.Program (λ _ → M.Flag) tt → Bool
outcome (M.P.ret b) = lower b
outcome (M.P.call cmd next) = false

observed : S.Form → Bool
observed z = outcome (S.execute z tt*)

executes-false : observed (S.node example) ≡ false
executes-false = refl

cannot-contract-true : S.node example ≡ S.node yes → ⊥
cannot-contract-true p = false≢true (cong observed p)

-- A tag that identifies the true constructor will misclassify the
-- transported guard when its result is used as a contraction witness.
no-uniform-tag-contraction :
  (tag : ∀ {G B t} → M.Tm G B t → Maybe Bool) →
  tag (M.trueT {G = Unit*}) ≡ just true →
  (∀ {v} (c : S.Guard v) → tag c ≡ just true →
    S.node (S.branch c yes no) ≡ S.node yes) → ⊥
no-uniform-tag-contraction tag at-true contract =
  cannot-contract-true (contract carried (unchanged tag ∙ at-true))
