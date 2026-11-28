{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeObserverLoopGrowth where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; fiber; invEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv; isProp→isContrPathP)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Int using (ℤ; pos; 0≢1-ℤ; inj-z+)
open import Cubical.Data.Sigma.Properties using (fiberProjEquiv)
import Cubical.HITs.S1.Base as S
import Cubical.HITs.S1.Properties as S1
import GenerativeRegraftChange as Change
import GenerativeObserverExtension as E

-- Add a new loop at an existing case. No new components are added.
-- Extension compares both parties' entire old rule, including actions
-- on every paid merge, against the restriction of the candidate.
module Around {r} (R : S.S¹ → Type r) where
  open E.Along (λ (_ : Unit) → S.base) R public using (module Old; module New; restrict)
    renaming (section to limit; extends to run-extension)

  Fee : R S.base → Type r
  Fee u = PathP (λ i → R (S.loop i)) u u

  private
    describe : New.Sections ≃ Σ (R S.base) Fee
    describe = isoToEquiv (iso (λ g → g S.base , congP g S.loop)
      (λ z → S1.elim R (fst z) (snd z)) (λ _ → refl) entire)
      where
      entire : (g : New.Sections) → S1.elim R (g S.base) (congP g S.loop) ≡ g
      entire g i S.base = g S.base
      entire g i (S.loop j) = g (S.loop j)

    at-unit : Old.Sections ≃ R S.base
    at-unit = isoToEquiv (iso (λ g → g tt) (λ u _ → u) (λ _ → refl) (λ _ → refl))

  seed : Old.Observer → R S.base
  seed old = fst Old.summarize old tt

  obligation : (old : Old.Observer) → fiber restrict old ≃ Fee (seed old)
  obligation old = run-extension old
    ∙ₑ Change.matching describe at-unit limit fst (λ _ → refl) (fst Old.summarize old)
    ∙ₑ invEquiv (fiberProjEquiv (R S.base) Fee (seed old))

  -- A proof-irrelevant predicate already inhabited at the old case
  -- extends uniquely around every new turn. Its transported proof
  -- and its prior proof coincide in that arrival's proposition.
  predicate-survives : ((y : S.S¹) → isProp (R y)) (old : Old.Observer) → isContr (fiber restrict old)
  predicate-survives prop old = isOfHLevelRespectEquiv 0 (invEquiv (obligation old))
    (isProp→isContrPathP (λ i → prop (S.loop i)) (seed old) (seed old))

-- The integer cover admits no globally coherent extension at any
-- starting integer. Each single run can still transport that integer
-- and return the observed winding (GenerativeRegraftHelix.shows).
module Integer where
  open Around S.helix
  fails : (old : Old.Observer) → fiber restrict old → ⊥
  fails old ext = 0≢1-ℤ (inj-z+ {z = seed old} {l = pos 0} {n = pos 1}
    (sym (fromPathP (fst (obligation old) ext))))
