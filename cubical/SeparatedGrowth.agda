{-# OPTIONS --cubical --safe --guardedness #-}
module SeparatedGrowth where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; fiber)
open import Cubical.Foundations.HLevels using (isContrΠ)
open import Cubical.Data.Empty.Base as Empty using (⊥)
open import Cubical.Data.Sigma.Properties using (Σ-contractSnd)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr)
import FiberGrowth

-- A chart can be proved disjoint after its rim has already been fixed.
-- In that case re-use the installed coordinates, without replacing
-- either boundary map by one from a new presentation of the empty type.
module At {o n r e} {Old : Type o} {New : Type n} {Rim : Type r}
  (left : Rim → Old) (right : Rim → New) (E : Pushout left right → Type e)
  (saved : (x : Old) → E (inl x)) (no-rim : Rim → ⊥) where
  private module G = FiberGrowth.Growth left right E using (Added; restrict; growth-obligations; extend)
  Fresh = G.Added
  Image = fiber G.restrict saved

  only-new : Image ≃ Fresh
  only-new = G.growth-obligations saved ∙ₑ
    Σ-contractSnd (λ _ → isContrΠ (λ s → Empty.rec (no-rim s)))

  install : Fresh → Image
  install fresh = G.extend saved (fresh , λ s → Empty.rec (no-rim s)) , refl

  old-paid : (fresh : Fresh) (v : Old) → fst (install fresh) (inl v) ≡ saved v
  old-paid fresh v = refl

  new-paid : (fresh : Fresh) (v : New) → fst (install fresh) (inr v) ≡ fresh v
  new-paid fresh v = refl
