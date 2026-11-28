{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSliceAlias where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Nat using (predℕ; snotz)
open import Cubical.Data.Unit.Base using (tt)
import PureLambdaSyntax as L
open import PureLambdaDiscrete using (varIndex)
import GenerativeTelescope as G
import GenerativeAnnotation as N
import GenerativeAnnotationMovement as Move
import GenerativeAnnotatedAdmission as Call
import GenerativeAnnotatedScope as C
import GenerativeRequestAdmission as Source
import GenerativeRequestGate as Gate
import GenerativeSliceRegraft as Slice
import GenerativeAnnotationTraversal as Tr
open import Cubical.Data.Sigma.Base using (_×_)
open import GenerativeSupportMask using (nil; mark; select)
open import GenerativeRenamingReflection using (Injective)

-- One ticket is issued to the elder of two written keys.
declarations : C.ScopeCode Source.Γ
declarations = C.snocC (C.snocC (C.snocC C.rootC N.nameC) N.nameC) (N.replyC (N.varC (L.vs L.vz)))

well : C.Well declarations
well = ((tt , tt) , tt) , tt

Δ = L.∅ L.▻ L.key L.▻ L.ticket
target : G.Tel Δ
target = G.snoc (G.snoc G.root G.name) (G.reply (L.var L.vz))
valid : G.Valid target
valid = G.snocV (G.snocV G.rootV G.nameF) (G.replyF (G.var L.vz))

alias : L.Ren Source.Γ Δ
alias L.vz = L.vz
alias (L.vs L.vz) = L.vs L.vz
alias (L.vs (L.vs L.vz)) = L.vs L.vz
alias (L.vs (L.vs (L.vs ())))

merged : Injective alias → ⊥
merged injective = snotz (cong predℕ (cong varIndex (injective (L.vs (L.vs L.vz)) (L.vs L.vz) refl)))

σ : Tr.Sub Source.Γ Δ
σ = λ v → N.varC (alias v)

private
  paid : Move.Substitution.Fit σ (C.scope declarations) target
  paid L.vz = tt , G.eq-reply L.eq-refl
  paid (L.vs L.vz) = tt , G.eq-name
  paid (L.vs (L.vs L.vz)) = tt , G.eq-name
  paid (L.vs (L.vs (L.vs ())))

module Elder = Slice.Packet declarations (Call.wire Call.origin) well target valid σ

keeps-only-elder-and-ticket : Elder.Cut.mask ≡ mark (mark (mark nil true) false) true
keeps-only-elder-and-ticket = refl

private
  restricted : L.Ren (select Elder.Cut.mask) Δ
  restricted = L.thenR Elder.inc alias

  unchanged : ∀ {a} (v : L.Var (select Elder.Cut.mask) a) → restricted v ≡ v
  unchanged L.vz = refl
  unchanged (L.vs L.vz) = refl
  unchanged (L.vs (L.vs ()))

  local-injection : Injective restricted
  local-injection v w same = sym (unchanged v) ∙ same ∙ unchanged w

survives : Elder.Old.grade Elder.Old.receive ≡ Elder.New.grade Elder.New.receive
survives = Elder.computed-injection (Elder.restrict-fit paid) restricted (λ _ → L.eq-refl) local-injection

-- Replacing the discarded argument's binder annotation by the sibling
-- includes both old keys in this source packet. This time the very same
-- alias fixes a previously wrong ticket, and both target programs coincide.
module Sibling = Slice.Packet declarations (Call.wire Call.sibling) well target valid σ
uses-both : Sibling.Cut.mask ≡ mark (mark (mark nil true) true) true
uses-both = refl

same-target : Elder.target ≡ Sibling.target
same-target = refl

ready-after-alias : Elder.New.grade Elder.New.receive ≡ Gate.ready
ready-after-alias = sym survives ∙ refl

changed-after-alias : (Sibling.Old.grade Sibling.Old.receive ≡ Gate.key-error) ×
  (Sibling.New.grade Sibling.New.receive ≡ Gate.ready)
changed-after-alias = refl , ready-after-alias
