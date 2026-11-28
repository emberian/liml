{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeNormalSubstitution where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaNormal as L
import PureLambdaSubstitutions as N
import PureLambdaSoundness as P
import GenerativeTelescopeConversion as Families
import GenerativeTelescopeActions as A
import GenerativeTelescopeSubstitution as S
import GenerativeTelescopeReadback as C
import GenerativeReadback as R
open import GenerativeTelescope
open import GenerativeTelescopeContext

private variable
  Γ Δ Θ Ξ : L.Ctx

-- Normalizing the term in one slot also changes every later reply type
-- which mentions that slot. Constructing the prefix first gives the
-- actual typed substitution needed to form each new target family.
entries : {T : Tel Γ} {U : Tel Δ} (σ : L.Sub Γ Δ) →
  Valid T → Valid U → S.SubFit T U σ → S.SubFit T U (N.writeSub (N.readSub σ))
entries σ rootV W d ()
entries {T = snoc T A} {U = U} σ (snocV V F) W d = extend
  where
  prefix : L.Sub _ _
  prefix v = σ (L.vs v)
  canonical : L.Sub _ _
  canonical = N.writeSub (N.readSub σ)

  slots : S.SubFit T U prefix
  slots v = S.retag (A.sub-ren L.wk σ (lookup T v)) (d (L.vs v))

  checked : S.SubFit T U (N.writeSub (N.readSub prefix))
  checked = entries prefix V W slots

  extend : S.SubFit (snoc T A) U canonical
  extend L.vz = S.retag (sym (A.sub-ren L.wk canonical A))
    (conv (A.sub-index (λ v → P.normalizes (prefix v)) A) (S.substituteForm checked F)
      (R.readback W (S.retag (A.sub-ren L.wk σ A) (d L.vz))))
  extend (L.vs v) = S.retag (sym (A.sub-ren L.wk canonical (lookup T v))) (checked v)

-- A portable map stores a beta-normal eta-long program and a typed
-- derivation at each dependent variable. The qualifications of a slot
-- are interpreted using exactly the same list of programs.
record Map (T : Tel Γ) (U : Tel Δ) : Type where
  constructor fitted
  field
    code : N.NSub Γ Δ
    checks : S.SubFit T U (N.writeSub code)
open Map public

read : {T : Tel Γ} {U : Tel Δ} (σ : L.Sub Γ Δ) →
  Valid T → Valid U → S.SubFit T U σ → Map T U
read σ V W d = fitted (N.readSub σ) (entries σ V W d)

-- Readback can additionally normalize both complete endpoint telescopes.
-- The layouts are related by typed redeclarations in opposite directions.
normalize : {T : Tel Γ} {U : Tel Δ} (σ : L.Sub Γ Δ) →
  Valid T → Valid U → S.SubFit T U σ → Map (C.normal T) (C.normal U)
normalize {T = T} {U} σ V W d = read σ (C.valid V) (C.valid W)
  (λ v → retelescopeHas W (C.sound U) (S.compose {T = C.normal T} {U = T} {Z = U}
    (redeclare (C.valid V) (ctx-sym (C.sound T))) d v))

identity : {T : Tel Γ} → Valid T → Map T T
identity V = read L.idS V V S.identity

compose : ∀ {T : Tel Γ} {U : Tel Δ} {Z : Tel Θ} →
  Valid T → Valid Z → Map T U → Map U Z → Map T Z
compose {T = T} {U} {Z} V W (fitted f d) (fitted g e) = read (λ v → L.substT (N.writeSub g) (L.embed (f v)))
  V W (S.compose {T = T} {U = U} {Z = Z} d e)

-- These equations concern the *actual code* of checked maps. They leave
-- the space of typing derivations and the later contextual clock available.
unit-left : ∀ {T : Tel Γ} {U : Tel Δ} (V : Valid T) (W : Valid U) (f : Map T U) →
  Path (N.NSub Γ Δ) (code (compose V W (identity V) f)) (code f)
unit-left V W f = N.unit-left (code f)

unit-right : ∀ {T : Tel Γ} {U : Tel Δ} (V : Valid T) (W : Valid U) (f : Map T U) →
  Path (N.NSub Γ Δ) (code (compose V W f (identity W))) (code f)
unit-right V W f = N.unit-right (code f)

associate : ∀ {T : Tel Γ} {U : Tel Δ} {Y : Tel Θ} {Z : Tel Ξ} →
  (V : Valid T) (W : Valid U) (Q : Valid Y) (B : Valid Z) (f : Map T U) (g : Map U Y) (h : Map Y Z) →
  Path (N.NSub Γ Ξ) (code (compose V B (compose V Q f g) h)) (code (compose V B f (compose W B g h)))
associate V W Q B f g h = N.associative (code f) (code g) (code h)

family : ∀ {a T U} → Map {Γ} {Δ} T U → Families.Normal Γ a → Families.Normal Δ a
family {a = a} f A = Families.read (subTy (N.writeSub (code f)) (Families.emit a A))

-- Calling at the normalized map computes the same family and program as
-- substituting first in the original source. This compares both components
-- of the written call result, including keys which mention earlier slots.
family-at-read : ∀ {a} {T : Tel Γ} {U : Tel Δ} (σ : L.Sub Γ Δ) (A : Ty Γ a)
  (V : Valid T) (W : Valid U) (d : S.SubFit T U σ) →
  family {a = a} (read σ V W d) (Families.read A) ≡ Families.read (subTy σ A)
family-at-read σ A V W d = Families.invariant (A.eq-sym
  (A.eq-trans (A.sub-eq σ (Families.sound A))
    (A.sub-index (λ v → P.normalizes (σ v)) (Families.normal A))))

call : ∀ {a} {T : Tel Γ} {U : Tel Δ} {A : Ty Γ a} {n : L.Nf Γ a}
  (f : Map T U) → Valid U → Has T A (L.embed n) →
  Has U (subTy (N.writeSub (code f)) A) (L.embed (N.act (code f) n))
call f W d = R.readback W (S.substituteHas (checks f) d)
