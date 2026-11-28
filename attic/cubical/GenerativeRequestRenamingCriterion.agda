{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRequestRenamingCriterion where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty.Base using (rec)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import PureLambdaDiscrete using (varDiscrete)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeActions as Eq
import GenerativeTelescopeSubstitution as Scope
import GenerativeAnnotatedRequest as Raw
import GenerativeWirePacket as Wire
import GenerativeMonicRegraft as Mono
import GenerativeRenamingSurvey as Survey
open import GenerativeRenamingReflection using (Injective; lift-injective)
open import GenerativeRenamingDistinguishingCall using (Pays; module Ports; module Merged; module Payment)

private variable Γ Δ : L.Ctx

-- With the standard key and issued ticket in scope, reflection of wire
-- admission for *every* old program is exactly injectivity of the slot map.
-- The converse does not claim a change to each existing request.
module AllPaid (T : G.Tel Γ) (V : G.Valid T) (U : G.Tel Δ) (W : G.Valid U)
  (r : L.Ren Γ Δ) (pays : Pays T U r) where
  private
    module Src = Ports T V
    module Dst = Ports U W
    s = L.liftR {A = L.ticket} (L.liftR {A = L.key} r)
    lifted : Pays Src.cut Dst.cut s
    lifted = Payment.under (L.liftR r) Src.K Dst.K (Payment.under r T U pays G.eq-name) (G.eq-reply L.eq-refl)
    checkable = Payment.usable s Src.cut Dst.cut lifted

  module Packet (d : Raw.Operands _) where
    module Old = Wire.At Src.cut Src.valid (Wire.emit d)
    module New = Wire.At Dst.cut Dst.valid (Wire.emit (Mono.Renaming.frame s d))

    transfer : Injective r → New.Opening → Old.Opening
    transfer inj o = Old.opened d refl (F.behind actual)
      where
      module F = Mono.Renaming.Frame s (Mono.ren-monic s (lift-injective _ (lift-injective r inj)))
          Src.cut Dst.cut Src.valid Dst.valid checkable d using (behind)
      module O = New.Opening o
      actual = subst (Raw.At.Receipt Dst.cut Dst.valid) (Wire.unique O.exact) O.receipt

  ReflectsOpenings = (d : Raw.Operands _) → Packet.New.Opening d → Packet.Old.Opening d

  criterion : (Injective r → ReflectsOpenings) × (ReflectsOpenings → Injective r)
  criterion .fst inj d = Packet.transfer d inj
  criterion .snd reflect v w joined with varDiscrete v w
  ... | yes equality = equality
  ... | no old = rec (M.no-opening (reflect M.operands M.opens))
    where module M = Merged T V U W r pays v w old joined using (operands; no-opening; opens)

  decide : Dec ReflectsOpenings
  decide with Survey.decide r
  ... | yes injective = yes (fst criterion injective)
  ... | no merged = no (λ reflects → merged (snd criterion reflects))

module All {Γ Δ} (T : G.Tel Γ) (V : G.Valid T) (U : G.Tel Δ) (W : G.Valid U)
  (r : L.Ren Γ Δ) (fit : Scope.RenFit T U r) =
  AllPaid T V U W r (λ v → Eq.eq-path (sym (fit v)))
