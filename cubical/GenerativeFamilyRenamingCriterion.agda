{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeFamilyRenamingCriterion where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Empty.Base using (⊥; rec)
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.Data.Nat using (discreteℕ)
open import PureLambdaDiscrete using (varIndex; varIndex-inj)
import PureLambdaSyntax as L
import PureLambdaStructure as S
open import PureLambdaSoundness using (readback-complete)
import GenerativeTelescope as G
import GenerativeTelescopeActions as Eq
import GenerativeTelescopeSubstitution as Sub
import GenerativeTelescopeConversion as Normal
open import GenerativeRenamingReflection using (Injective; reflect-family; wk-injective)
open import GenerativeRenamingCriterion using (query; reader-injective)

private variable
  Γ Δ : L.Ctx
  a : L.Ty

-- The observer is itself bound by the source family. Its result is a
-- key, so any loss of distinction between its inputs reaches a reply type.
probe : G.Ty Γ a → L.Var Γ a → G.Ty Γ ((a L.⇒ L.key) L.⇒ L.ticket)
probe A v = G.pi (G.pi A G.name) (G.reply (query v))

probe-injective : (A : G.Ty Γ a) (v w : L.Var Γ a) → probe A v G.≅ probe A w → v ≡ w
probe-injective A v w e = reader-injective v w
  (readback-complete (query v) (query w) (cong snd (Normal.invariant e)))

collision : (r : L.Ren Γ Δ) (A : G.Ty Γ a) (v w : L.Var Γ a) → r v ≡ r w →
  G.renTy r (probe A v) G.≅ G.renTy r (probe A w)
collision r A v w p = G.eq-pi (Eq.eq-refl (G.renTy r (G.pi A G.name)))
  (G.eq-reply (S.eq-path (cong query p)))

-- Raw arities can always be realized syntactically after binding one
-- key to use in any ticket leaf. Formation at a particular telescope is
-- handled separately below.
private
  shape : (a : L.Ty) → L.Var Γ L.key → G.Ty Γ a
  shape L.key _ = G.name
  shape L.ticket z = G.reply (L.var z)
  shape (a L.⇒ b) z = G.pi (shape a z) (shape b (L.vs z))
  shape (a L.⊗ b) z = G.sigma (shape a z) (shape b (L.vs z))

RawReflection : L.Ren Γ Δ → Type
RawReflection {Γ = Γ} r = ∀ {a} (A B : G.Ty Γ a) → G.renTy r A G.≅ G.renTy r B → A G.≅ B

raw-criterion : (r : L.Ren Γ Δ) → (Injective r → RawReflection r) × (RawReflection r → Injective r)
raw-criterion r .fst h A B = reflect-family r h {A} {B}
raw-criterion {Γ} r .snd reflects {a} v w p = wk-injective v w (probe-injective A (L.vs v) (L.vs w)
  (second (reflects (G.pi G.name (probe A (L.vs v))) (G.pi G.name (probe A (L.vs w)))
    (G.eq-pi G.eq-name (collision (L.liftR r) A (L.vs v) (L.vs w) (cong L.vs p))))))
  where
  A : G.Ty (Γ L.▻ L.key) a
  A = shape a L.vz
  second : ∀ {b} {B C : G.Ty (Γ L.▻ L.key) b} → G.pi G.name B G.≅ G.pi G.name C → B G.≅ C
  second (G.eq-pi _ e) = e

-- For actual resident code the reader accepts the variable's declared
-- family. A coalescing map pays for the types of the merged declarations.
probe-formed : {T : G.Tel Γ} {A : G.Ty Γ a} {v : L.Var Γ a} →
  G.Form T A → G.Has T A (L.var v) → G.Form T (probe A v)
probe-formed formed term = G.piF (G.piF formed G.nameF) (G.replyF
  (G.app G.nameF (G.var L.vz) (Sub.weaken term)))

FormedReflection : (T : G.Tel Γ) → L.Ren Γ Δ → Type
FormedReflection {Γ} T r = ∀ {a} {A B : G.Ty Γ a} → G.Form T A → G.Form T B →
  G.renTy r A G.≅ G.renTy r B → A G.≅ B

module Paid (T : G.Tel Γ) (valid : G.Valid T) (U : G.Tel Δ) (r : L.Ren Γ Δ)
  (slot-type : ∀ {a} (v : L.Var Γ a) → G.renTy r (G.lookup T v) G.≅ G.lookup U (r v)) where

  record NewEquation : Type where
    constructor apart
    field
      {arity} : L.Ty
      first second : G.Ty Γ arity
      first-formed : G.Form T first
      second-formed : G.Form T second
      before : first G.≅ second → ⊥
      after : G.renTy r first G.≅ G.renTy r second

  -- Produce a pair the receiving vat really can equate. If the old
  -- declared types differ, those types themselves witness the change.
  -- Otherwise both arguments may go to the *same* typed key reader.
  exhibit : (v w : L.Var Γ a) → (v ≡ w → ⊥) → r v ≡ r w → NewEquation
  exhibit v w distinct joined with Normal.conversion (G.lookup T v) (G.lookup T w)
  ... | no different = apart _ _ (Sub.lookupForm valid v) (Sub.lookupForm valid w) different
    (Eq.eq-trans (slot-type v) (Eq.eq-trans (Eq.eq-path (cong (G.lookup U) joined)) (Eq.eq-sym (slot-type w))))
  ... | yes equal = apart _ _
    (probe-formed {v = v} F (G.var v))
    (probe-formed {v = w} F (G.conv (Eq.eq-sym equal) F (G.var w)))
    (λ e → distinct (probe-injective A v w e)) (collision r A v w joined)
    where
    A = G.lookup T v
    F = Sub.lookupForm valid v

  formed-criterion : (Injective r → FormedReflection T r) × (FormedReflection T r → Injective r)
  formed-criterion .fst h {A = A} {B} _ _ = reflect-family r h {A} {B}
  formed-criterion .snd reflects v w p with discreteℕ (varIndex v) (varIndex w)
  ... | yes same = varIndex-inj same
  ... | no distinct = rec (before (reflects first-formed second-formed after))
    where
    open NewEquation (exhibit v w (λ e → distinct (cong varIndex e)) p)
