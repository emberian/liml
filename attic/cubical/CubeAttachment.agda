{-# OPTIONS --cubical --safe --guardedness #-}
module CubeAttachment where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; fiber)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; fiberProjEquiv)

-- A change of clock may identify two previously parallel comparisons of
-- runs. No new points, runs or two-dimensional comparisons are introduced.
module Attach {ℓ} {X : Type ℓ} {x y : X} {p q : x ≡ y} (r s : p ≡ q) where
  data Grown : Type ℓ where
    old : X → Grown
    cube : cong (cong old) r ≡ cong (cong old) s

  module Policy {e} (P : Grown → Type e) where
    Saved = (a : X) → P (old a)
    Extended = (a : Grown) → P a
    restrict : Extended → Saved
    restrict t a = t (old a)

    Due : Saved → Type e
    Due f = PathP (λ i → SquareP (λ j k → P (cube i j k)) (cong f p) (cong f q) refl refl)
                  (cong (cong f) r) (cong (cong f) s)

    regraft : (f : Saved) → Due f → Extended
    regraft f h (old a) = f a
    regraft f h (cube i j k) = h i j k

    all : Extended ≃ Σ Saved Due
    all = isoToEquiv (iso (λ t → restrict t , λ i j k → t (cube i j k))
      (λ z → regraft (fst z) (snd z)) (λ _ → refl)
      (λ t → funExt λ { (old _) → refl ; (cube i j k) → refl }))

    exact : (f : Saved) → fiber restrict f ≃ Due f
    exact f = Σ-cong-equiv-fst {B = λ z → fst z ≡ f} all
      ∙ₑ invEquiv (fiberProjEquiv Saved Due f)
