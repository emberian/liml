{-# OPTIONS --cubical --safe --guardedness #-}
module FaceAttachment where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; fiber)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; fiberProjEquiv)

-- The growing reply fiber retains all old cases and routes and adds an
-- equality between two old parallel routes, including at arbitrary old
-- endpoints. The new generator constrains certificates on those routes.
module Attach {ℓ} {X : Type ℓ} {x y : X} (p q : x ≡ y) where
  data Grown : Type ℓ where
    old : X → Grown
    face : cong old p ≡ cong old q

  module Policy {ℓ′} (P : Grown → Type ℓ′) where
    Saved = (u : X) → P (old u)
    Extended = (u : Grown) → P u

    restrict : Extended → Saved
    restrict f u = f (old u)

    Due : Saved → Type ℓ′
    Due h = SquareP (λ i j → P (face i j)) (cong h p) (cong h q) refl refl

    install : (h : Saved) → Due h → Extended
    install h c (old u) = h u
    install h c (face i j) = c i j

    all : Extended ≃ Σ Saved Due
    all = isoToEquiv (iso (λ f → restrict f , λ i j → f (face i j))
      (λ z → install (fst z) (snd z)) (λ _ → refl)
      (λ f → funExt λ { (old u) → refl ; (face i j) → refl }))

    -- Fix the entire pre-growth policy as a section, including whichever
    -- higher values it had assigned to old histories. The space of
    -- regrafts is exactly the space of displayed fillers of the new face.
    exact : (h : Saved) → fiber restrict h ≃ Due h
    exact h = Σ-cong-equiv-fst {B = λ z → fst z ≡ h} all
      ∙ₑ invEquiv (fiberProjEquiv Saved Due h)
