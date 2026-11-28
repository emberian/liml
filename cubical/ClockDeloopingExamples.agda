{-# OPTIONS --cubical --safe --guardedness #-}
module ClockDeloopingExamples where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (_≃_; fiber; invEquiv; invEq; _∙ₑ_)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Pointed.Base using (_→∙_)
open import Cubical.Data.Sigma using (Σ-cong-equiv-fst; Σ-cong-equiv-snd)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
import Cubical.HITs.Delooping.Two.Base as C
import Cubical.HITs.EilenbergMacLane1 as EM
import Cubical.HITs.S1 as Circle
import Cubical.Homotopy.EilenbergMacLane.Properties as K
import ClockRelationSection as R
import ClockExtensionExamples as E

-- Identify the two presentations of the base clock, with both directions
-- computing on the selected basepoint. In BoolGroup the unit is true.
module BaseClock where
  B = EM.EM₁ E.C₂
  unit : B
  unit = EM.embase
  module M = R.Algebra E.C₂

  tick : M.Torsion
  tick = false , refl

  to : C.Bℤ₂ → B
  to = fst (M.realize tick)

  private
    step : Bool → C.base ≡ C.base
    step false = C.loop
    step true = refl

    law : (b c : Bool) → Square (step b)
      (step (GroupStr._·_ (snd E.C₂) b c)) refl (step c)
    law false false = C.loop²
    law false true i j = C.loop j
    law true false i j = C.loop (i ∧ j)
    law true true = refl

  from : B → C.Bℤ₂
  from = EM.rec E.C₂ C.trunc C.base step law

  to-from : (z : B) → to (from z) ≡ z
  to-from = EM.elimSet E.C₂ (λ z → EM.emsquash _ _) refl λ where
    false i j → EM.emloop false i
    true i j → EM.emloop-1g E.C₂ (~ j) i

  from-to : (z : C.Bℤ₂) → from (to z) ≡ z
  from-to = C.Elim.elim (λ z → from (to z) ≡ z) refl (λ i j → C.loop i)
    (isSet→SquareP (λ i j → C.trunc _ _) _ _ _ _)
    (isOfHLevel→isOfHLevelDep 3 (λ _ → isSet→isGroupoid (C.trunc _ _)))

  presentation : C.Bℤ₂ ≃ B
  presentation = isoToEquiv (iso to from to-from from-to)

  -- Precomposition is an equivalence of pointed mapping spaces; its
  -- effect on the basepoint receipt is judgmentally the identity.
  change-source : ∀ {ℓ} {A : Type ℓ} (a : A) →
    ((B , unit) →∙ (A , a)) ≃ ((C.Bℤ₂ , C.base) →∙ (A , a))
  change-source a = Σ-cong-equiv-fst {B = λ h → h C.base ≡ a}
    (isoToEquiv (iso (λ f z → f (to z)) (λ f z → f (from z))
      (λ f → funExt λ z → cong f (from-to z))
      (λ f → funExt λ z → cong f (to-from z))))

module Quotient {G : Group₀} (q : GroupHom G E.C₂) where
  module P = R.Projection q
  open BaseClock

  Delooped : Type
  Delooped = (B , unit) →∙ (EM.EM₁ G , EM.embase)

  project : Delooped → ((B , unit) →∙ (B , unit))
  project (f , p) = (λ z → K.inducedFun-EM₁ q (f z)) , cong (K.inducedFun-EM₁ q) p

  -- A pointed homotopy witnessing Bq ∘ s = id is part of a splitting.
  Sections = fiber project ((λ z → z) , refl)

  classify : Sections ≃ E.TorsionLift q
  classify = Σ-cong-equiv-snd (λ s → congEquiv (change-source unit))
    ∙ₑ Σ-cong-equiv-fst {B = λ s → P.post s ≡ M.realize tick} (change-source EM.embase)
    ∙ₑ P.pinned-lifts tick

  algebraic-sections : Sections ≃ E.Sections q
  algebraic-sections = classify ∙ₑ invEquiv (isoToEquiv (E.sections≅torsion q))

c₄-obstruction : Quotient.Sections E.q₄ → ⊥
c₄-obstruction s = E.c₄-no-torsion-lift (fst (Quotient.classify E.q₄) s)

product-two-sections : Quotient.Sections E.q× ≃ Bool
product-two-sections = Quotient.classify E.q× ∙ₑ isoToEquiv E.square-torsion-lifts

c₆-unique-section : isContr (Quotient.Sections E.q₆)
c₆-unique-section = isOfHLevelRespectEquiv 0 (invEquiv (Quotient.classify E.q₆))
  E.c₆-unique-torsion-lift

-- The old free-clock program retains a specific generator. Changing its
-- clock now tests that very generator, even if its public projection agrees
-- with the projection of another generator admitting an extension.
module FreeArchive (G : Group₀) where
  module M = R.Algebra G
  module F = R.NewEquation (λ _ → EM.EM₁ G) (λ _ → EM.emsquash)

  archive : (g : fst G) → F.Archive M.pt
  archive g = F.record-tick (EM.emloop g)

  Extensions : fst G → Type
  Extensions g = fiber (F.restrict {M.pt}) (archive g)

  classify : (g : fst G) → Extensions g ≃ M.OrderTwo g
  classify g = F.residual-for-tick (EM.emloop g) ∙ₑ M.M.relation (EM.emloop g)
    ∙ₑ invEquiv (M.square-coordinates g)

module SixReceipts where
  open import Cubical.Data.Fin.Literals
  open import Cubical.Data.Nat.Literals
  open import Cubical.Data.Fin using (toℕ-injective)
  module Private = FreeArchive E.C₆
  module Public = FreeArchive E.C₂

  publish : Private.F.Archive Private.M.pt → Public.F.Archive Public.M.pt
  publish (s , e) = (λ z → K.inducedFun-EM₁ E.q₆ (s z)) , cong (K.inducedFun-EM₁ E.q₆) e

  same-public-archive : publish (Private.archive 1) ≡ publish (Private.archive 3)
  same-public-archive i .fst Circle.base = EM.embase
  same-public-archive i .fst (Circle.loop j) = EM.emloop false j
  same-public-archive i .snd j = EM.embase

  one-fails : Private.Extensions 1 → ⊥
  one-fails extension = E.c₆-naive-fails (fst (Private.classify 1) extension)

  three-survives : isContr (Private.Extensions 3)
  three-survives = center , Private.F.unique-extension (Private.archive 3) center
    where center = invEq (Private.classify 3) (toℕ-injective refl)

  -- Even a proof-relevant public guard cannot be simultaneously sound for
  -- receipt 1 and complete for receipt 3. Its evidence transports along the
  -- path between the entire two published programs, including their pins.
  no-public-guard : ∀ {ℓ} (Guard : Public.F.Archive Public.M.pt → Type ℓ) →
    (Guard (publish (Private.archive 1)) → Private.Extensions 1) →
    (Private.Extensions 3 → Guard (publish (Private.archive 3))) → ⊥
  no-public-guard Guard sound complete =
    one-fails (sound (subst Guard (sym same-public-archive) (complete (fst three-survives))))
