{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeObserverExtension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; fiber; invEq; secEq; equivΠCod; idEquiv; invEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (fiberProjEquiv)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sum.Properties using (Π⊎≃)
import GenerativeRegraftUniversality
import GenerativeRegraftObservation
import GenerativeRegraftChange as Change

private
  module V = GenerativeRegraftUniversality.Family
  module Run = GenerativeRegraftObservation.Captures

-- This single program can be run on independently chosen western and
-- eastern warrants. Its output lives over the eastern arrival.
module World {ℓ r} (X : Type ℓ) (R : X → Type r) where
  Observer = (x y : X) → V.Merges X x y → R y
  Sections = (x : X) → R x
  summarize : Observer ≃ Sections
  summarize = equivΠCod (λ x → Run.Results.classify X x R)

module Along {ℓ r} {X Y : Type ℓ} (f : X → Y) (R : Y → Type r) where
  module Old = World X (λ x → R (f x))
  module New = World Y R

  restrict : New.Observer → Old.Observer
  restrict g x y m = g (f x) (f y) (Change.Change.At.push f x y m)

  section : New.Sections → Old.Sections
  section g x = g (f x)

  seed-line : (g : New.Observer) → fst Old.summarize (restrict g) ≡ section (fst New.summarize g)
  seed-line g = funExt λ x → cong (g (f x) (f x)) (cong (invEq (V.represents Y (f x) (f x)))
    (cong (cong f) (secEq (V.represents X x x) refl)))

  -- The comparison in this fiber asks that the entire old continuation
  -- be preserved, for both varying parties and every paid merge.
  extends : (old : Old.Observer) → fiber restrict old ≃ fiber section (fst Old.summarize old)
  extends = Change.matching New.summarize Old.summarize restrict section seed-line

-- Disjoint growth asks for exactly a section on the added cases.
module More {ℓ r} (X Z : Type ℓ) (R : X ⊎ Z → Type r) where
  open Along (inl {A = X} {B = Z}) R using (module Old; module New; restrict; section; extends)
  Fresh = (z : Z) → R (inr z)
  extensions : (old : Old.Observer) → fiber restrict old ≃ Fresh
  extensions old = extends old
    ∙ₑ Change.matching Π⊎≃ (idEquiv Old.Sections) section fst (λ _ → refl) (fst Old.summarize old)
    ∙ₑ invEquiv (fiberProjEquiv Old.Sections (λ _ → Fresh) (fst Old.summarize old))
