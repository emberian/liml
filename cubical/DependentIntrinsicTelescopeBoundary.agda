{-# OPTIONS --cubical --safe --guardedness #-}
module DependentIntrinsicTelescopeBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; true; false≢true)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Unit using (Unit; tt; tt*; isContrUnit)
import DependentIntrinsicTelescope
import DependentIntrinsicScope
import DependentIntrinsicSourceBoundary as B

module P = DependentIntrinsicTelescope.Model Bool Unit (λ k _ → B.OK k)
module Scope = DependentIntrinsicScope.Model Bool Unit (λ k _ → B.OK k)
module I = P.I
module S = P.S

free = P.child (P.seed B.ground) P.name
fixed = P.seed B.pinned

module Generic (t : P.Tel) where
  module X = B.Identity (P.cut t)
  r : P.Form (P.child t P.name) X.answer
  r = P.reply (P.top P.name)

  domain : P.Form t X.A
  domain = P.pi P.name (P.pi r (P.weakened r r))

  argument : P.Expr t X.A X.inhabitant
  argument = P.lam P.name (P.lam r (P.top r))

module F = Generic free
module X = Generic fixed

outer : P.Form free B.outer-reply
outer = P.reply (P.top P.name)

guard : P.Form free B.guard
guard = P.pi P.name (P.pi F.r (P.weakened (P.weakened outer P.name) F.r))

guarded = P.child free guard
local = P.child fixed X.domain

same-total-cut : P.cut guarded ≡ P.cut local
same-total-cut = B.same-extended

-- The full semantic cut equivalence holds, while every identification of the
-- presentations would identify their parents. One parent has both key values
-- and the other has just its pinned value.
different-presentations : guarded ≡ local → ⊥
different-presentations p = false≢true (cong (λ γ → fst (snd γ))
  (isContr→isProp parent-contr (tt , false , tt*) (tt , true , tt*)))
  where
  parent-contr : isContr (I.World (P.cut free))
  parent-contr = transport (λ i → isContr (I.World (P.cut (P.parent (p (~ i)))))) isContrUnit

old-key : P.Expr guarded (S.Name (P.cut guarded)) (B.slot (P.cut guarded))
old-key = P.wk guard (P.top P.name)

-- Directly at the term level, even an alternate means of obtaining this
-- body at the pinned child would let the resident close over an unbound name.
refuse-body : P.Expr local (S.Name (P.cut local)) (B.slot (P.cut local)) → ⊥
refuse-body d = Scope.no-key-at-seed B.pinned
  (P.app X.domain P.name (P.lam X.domain d) X.argument)

refuse-source : P.Expr fixed (S.Name B.pinned) B.source → ⊥
refuse-source = Scope.no-key-at-seed B.pinned
