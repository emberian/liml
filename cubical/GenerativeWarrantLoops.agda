{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeWarrantLoops where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEq; fiber; isEquiv)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Unit using (Unit; tt; Unit*; tt*; UnitToType≃)
open import Cubical.Data.Int.Base using (ℤ)
open import Cubical.HITs.S1.Base using (S¹; base; basedΩS¹≡ℤ)
import PureLambdaSyntax as L
import GenerativeTelescope as S
import GenerativeTelescopeSubstitution as Z
import GenerativeCutRealization
import GenerativeMergedReplay
import GenerativeWarrants

-- A name and one paid ticket can store an arbitrary homotopy type X.
-- Identifying two copies of a run must compare their actual warrants.
module Copies {ℓ} (X : Type ℓ) where
  private
    Point = Unit* {ℓ}
    Answer : Point → Point → Type ℓ
    Answer _ _ = X
  module C = GenerativeCutRealization.Model Point Point Answer
  open GenerativeMergedReplay.Model Point Point Answer using (Run; run; module Family)
  module D = C.D
  names = S.snoc S.root S.name
  saved = S.snoc names (S.reply (L.var L.vz))
  Γ = L.∅ L.▻ L.key L.▻ L.ticket
  cut : D.Env Γ
  cut = D.extend (D.extend (λ ()) tt*) tt*

  open GenerativeWarrants.Model Point Point Answer using (evalW)

  ticket : S.Has saved (S.lookup saved L.vz) (L.var L.vz)
  ticket = S.var L.vz

  -- The equivalence reads exactly the generated ticket program: the
  -- family, written variable, and its actual independent receipt are known.
  warrants : C.ByVariable saved cut ≃ X
  warrants = isoToEquiv (iso {A = C.ByVariable saved cut} {B = X} (λ η → evalW ticket cut η) store (λ _ → refl) recover)
    where
    store : X → C.ByVariable saved cut
    store pay L.vz = pay
    store pay (L.vs L.vz) = tt*
    recover : (η : C.ByVariable saved cut) → Path (C.ByVariable saved cut) (store (evalW ticket cut η)) η
    recover η i L.vz = η L.vz
    recover η i (L.vs L.vz) = η (L.vs L.vz)

  -- The variable assignment really can be authored as an identity run at
  -- any offered x, without postulating a term of X in an empty telescope.
  identity-run : X → Run saved cut
  identity-run x = run saved (L.idS {Γ = Γ}) (Z.identity {T = saved})
    cut (invEq warrants x) (λ _ → refl)

  module Compare (r : Run saved cut) where
    module Other = Family Unit (λ _ → r)
    open Other.With r using (Bounds; merge)
    Common = Σ (C.ByVariable saved cut) Bounds
    origin : X
    origin = fst warrants (Run.arrives r)

    -- The merge receipts retain the entire loop type of the warrant.
    loops : Common ≃ (origin ≡ origin)
    loops = merge ∙ₑ UnitToType≃ (Path (C.ByVariable saved cut) (Run.arrives r) (Run.arrives r))
      ∙ₑ congEquiv {A = C.ByVariable saved cut} {B = X} {x = Run.arrives r} {y = Run.arrives r} warrants

module Circle where
  open Copies S¹
  open Compare (identity-run base)

  -- Identical code, raw cut and source warrant allow integer-many coherent
  -- ways to merge two copies. A guard may inspect that specific winding.
  windings : Common ≃ ℤ
  windings = loops ∙ₑ pathToEquiv (basedΩS¹≡ℤ origin)

  -- A host can ask for the common receipt with a specified winding. Both
  -- the selected receipt and its warrant of acceptance are determined.
  request : (n : ℤ) → isContr (fiber (fst windings) n)
  request = isEquiv.equiv-proof (snd windings)
