{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeWarrantLoops where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEq; fiber; isEquiv)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.HLevels using (isContrΣ)
open import Cubical.Data.Sigma.Properties using (Σ-contractFst)
open import Cubical.Data.Unit using (Unit; tt; Unit*; tt*; isContrUnit*; UnitToType≃)
open import Cubical.Data.Int.Base using (ℤ)
open import Cubical.HITs.S1.Base using (S¹; base; basedΩS¹≡ℤ)
import PureLambdaSyntax as L
import GenerativeTelescope as S
import GenerativeTelescopeSubstitution as Z
import GenerativeCutRealization
import GenerativeMergedReplay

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

  warrants : C.ByVariable saved cut ≃ X
  warrants = C.dictionary saved cut ∙ₑ Σ-contractFst (isContrΣ isContrUnit* (λ _ → isContrUnit*))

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
