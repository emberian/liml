{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRegraftCollapse where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (tt)
open import Cubical.Data.Nat using (znots)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeAnnotation as N
import GenerativeAnnotatedMap as Map
import GenerativeAnnotationMovement as M
import GenerativeAnnotationTraversal as Tr
import GenerativeAnnotatedRegraft as R
import GenerativeRegraftReflection as Reflect
import GenerativeAnnotatedAdmission as Borrow
import GenerativeRequestAdmission as Old
import GenerativeRequestGate as Gate
import GenerativeGateReflection as Rank
import GenerativeAnnotatedRequest as A

-- Both old key slots point to a single new key. A warrant is paid
-- independently for that key. Even the foreign annotation on the dead
-- argument is carried into the destination source program.
Δ = L.∅ L.▻ L.key L.▻ L.ticket
target = G.snoc (G.snoc G.root G.name) (G.reply (L.var L.vz))
valid : G.Valid target
valid = G.snocV (G.snocV G.rootV G.nameF) (G.replyF (G.var L.vz))

key : N.ExprCode Δ L.key
key = N.varC (L.vs L.vz)

m : Map.Args Δ Old.Γ
m = Map.entry (Map.entry (Map.entry Map.noArgs key) key) (N.varC L.vz)

paid : Map.Paid Old.cut target m
paid = ((tt , tt , G.eq-name) , tt , G.eq-name) , tt , G.eq-reply L.eq-refl

module Licensed = R.Recheck Old.cut target Old.valid valid (M.slots m) (M.paid-fit Old.cut target m paid)
  (Borrow.wire Borrow.origin)
module Foreign = A.At target valid (R.move (M.slots m) (Borrow.wire Borrow.sibling))

coalesced : R.move (M.slots m) (Borrow.wire Borrow.origin) ≡ R.move (M.slots m) (Borrow.wire Borrow.sibling)
coalesced = refl

relicensed : Foreign.Receipt
relicensed = subst (A.At.Receipt target valid) coalesced (Licensed.licensed Borrow.receipt)

new-status : Foreign.grade Foreign.receive ≡ Gate.ready
new-status = Foreign.complete Foreign.receive relicensed

source-denies : Borrow.Foreign.Receipt → ⊥
source-denies r = znots (cong Rank.rank (sym Borrow.refused ∙ Borrow.Foreign.complete Borrow.Foreign.receive r))

-- A locally paid map back that restored just the refused source would
-- reflect its new admission. Hence no such return exists even for this
-- single parked frame, regardless of how irrelevant slots are filled.
no-licensed-return : (τ : Tr.Sub Δ Old.Γ) → M.Substitution.Fit τ target Old.cut →
  R.move τ (R.move (M.slots m) (Borrow.wire Borrow.sibling)) ≡ Borrow.wire Borrow.sibling → ⊥
no-licensed-return τ fit p = source-denies (Back.reflect relicensed)
  where
  module Back = Reflect.At Old.cut target Old.valid valid (M.slots m) (M.paid-fit Old.cut target m paid)
    τ fit (Borrow.wire Borrow.sibling) p
