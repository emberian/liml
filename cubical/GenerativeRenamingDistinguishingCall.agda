{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRenamingDistinguishingCall where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (tt)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeActions as Eq
import GenerativeTelescopeSubstitution as Scope
open import GenerativeAnnotation using (family)
import GenerativeAnnotationQuotation as Q
import GenerativeAnnotationTraversal as Tr
import GenerativeAnnotationRenaming as Ren
import GenerativeAnnotationMovement as Move
import GenerativeAscriptionProbe as Probe
import GenerativeAnnotatedRequest as Raw
import GenerativeRequestGate as Gate
import GenerativeWirePacket as Wire
import GenerativeFreshAdmission as Fresh
import GenerativeFamilyRenamingCriterion as Criterion
open import GenerativeRenamingReflection using (wk-injective; reflect-family)

private variable
  Γ Δ : L.Ctx
  a : L.Ty

Pays : G.Tel Γ → G.Tel Δ → L.Ren Γ Δ → Type
Pays {Γ = Γ} T U r = ∀ {a} (v : L.Var Γ a) → G.renTy r (G.lookup T v) G.≅ G.lookup U (r v)

module Payment where
  under : (r : L.Ren Γ Δ) (T : G.Tel Γ) (U : G.Tel Δ) → Pays T U r →
    {A : G.Ty Γ a} {B : G.Ty Δ a} → G.renTy r A G.≅ B → Pays (G.snoc T A) (G.snoc U B) (L.liftR r)
  under r T U h {A} join L.vz = Eq.eq-trans (Eq.eq-path (Eq.ren-wk r A)) (Eq.ren-eq L.wk join)
  under r T U h join (L.vs v) = Eq.eq-trans (Eq.eq-path (Eq.ren-wk r (G.lookup T v))) (Eq.ren-eq L.wk (h v))

  usable : (r : L.Ren Γ Δ) (T : G.Tel Γ) (U : G.Tel Δ) → Pays T U r → Move.Rename.Fit r T U
  usable r T U h v = tt , Eq.eq-trans (Eq.eq-sym (h v)) (Eq.eq-path (sym (Tr.as-renaming r (G.lookup T v))))

open Payment

module Ports (T : G.Tel Γ) (V : G.Valid T) where
  K = G.snoc T G.name
  cut = G.snoc K (G.reply (L.var L.vz))
  valid : G.Valid cut
  valid = G.snocV (G.snocV V G.nameF) (G.replyF (G.var L.vz))

-- An arbitrary source scope may have no request key or warrant of its own.
-- Extend both sides by the same explicit address and its issued ticket.
-- The ascribed input of the probe is locally bound inside its function.
module Merged (T : G.Tel Γ) (V : G.Valid T) (U : G.Tel Δ) (W : G.Valid U)
  (r : L.Ren Γ Δ) (pays : Pays T U r) {a : L.Ty} (v w : L.Var Γ a)
  (old : v ≡ w → ⊥) (joined : r v ≡ r w) where
  private
    module Src = Ports T V
    module Dst = Ports U W

  source = Src.cut
  target = Dst.cut
  route : L.Ren _ _
  route = L.liftR {A = L.ticket} (L.liftR {A = L.key} r)

  private
    paid : Pays source target route
    paid = under (L.liftR r) Src.K Dst.K (under r T U pays G.eq-name) (G.eq-reply L.eq-refl)

    module F = Criterion.Paid source Src.valid target route paid
    pair = F.exhibit (L.vs (L.vs v)) (L.vs (L.vs w))
      (λ eq → old (wk-injective v w (wk-injective _ _ eq))) (cong (λ z → L.vs (L.vs z)) joined)
    module Diff = F.NewEquation pair
    module A = Q.FamilyImage (Q.quoteF Diff.first-formed)
    module B = Q.FamilyImage (Q.quoteF
      (Scope.weakenForm {A = family A.code} Diff.second-formed))
    d = Tr.Ren.form route A.code
    c = Tr.Ren.form (L.liftR route) B.code
    source-declaration = G.snoc source (family A.code)
    target-declaration = G.snoc target (family d)

  module Written = Probe.Source A.code B.code (L.vs L.vz) L.vz
  module Moved = Probe.Source d c (L.vs L.vz) L.vz
  module Origin = Written.At source Src.valid
  module Arrival = Moved.At target Dst.valid

  operands = Written.frame

  exact-frame : Fresh.frame route Written.frame ≡ Moved.frame
  exact-frame = refl

  private
    source-denied : Origin.condition → ⊥
    source-denied e = Diff.before (reflect-family L.wk wk-injective {Diff.first} {Diff.second}
      (Eq.eq-trans (Eq.eq-path (cong G.wkTy (sym A.erases))) (Eq.eq-trans e (Eq.eq-path B.erases))))

    image-domain = Ren.form route A.code ∙ cong (G.renTy route) A.erases
    image-claim = Ren.form (L.liftR route) B.code ∙ cong (G.renTy (L.liftR route)) B.erases ∙ Eq.ren-wk route Diff.second

    arrival-condition : Arrival.condition
    arrival-condition = Eq.eq-trans (Eq.eq-path (cong G.wkTy image-domain))
      (Eq.eq-trans (Eq.ren-eq L.wk Diff.after) (Eq.eq-path (sym image-claim)))

    domain-formed = Move.Renaming.form route source target (usable route source target paid) A.code A.checked
    claim-paid = under route source target paid (Eq.eq-path (sym (Ren.form route A.code)))
    claim-formed = Move.Renaming.form (L.liftR route) source-declaration target-declaration
      (usable (L.liftR route) source-declaration target-declaration claim-paid) B.code B.checked

    module Can = Arrival.Authorized domain-formed claim-formed refl (Eq.eq-refl _)

  -- The very first gate rejects the original key, and the same four
  -- authored programs under the paid renaming pass every receiving gate.
  blocked-key : Origin.R.grade Origin.R.receive ≡ Gate.key-error
  blocked-key = Origin.refuse source-denied

  license : Arrival.R.Receipt
  license = Can.receipt arrival-condition

  admitted : Arrival.R.grade Arrival.R.receive ≡ Gate.ready
  admitted = Can.admit arrival-condition

  module OldPacket = Wire.At source Src.valid (Wire.emit Written.frame)
  module NewPacket = Wire.At target Dst.valid (Wire.emit (Fresh.frame route Written.frame))

  -- Give the decoder only the unindexed word. An alternative parse
  -- cannot license the rejected frame: the arity-aware parse is unique.
  no-opening : OldPacket.Opening → ⊥
  no-opening o = source-denied (Origin.extract (Origin.R.Receipt.checked-key receipt))
    where
    module O = OldPacket.Opening o
    receipt = subst (Raw.At.Receipt source Src.valid) (Wire.unique O.exact) O.receipt

  opens : NewPacket.Opening
  opens = NewPacket.opened Moved.frame refl license
