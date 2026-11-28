{-# OPTIONS --cubical --safe --guardedness #-}
module ClockedEcho where

open import Cubical.Foundations.Prelude

-- A function may be transported while both its input and output move.
-- If both supplied routes contract, its endpoint acts as its source did.
echo : ∀ {ℓ e} {K : Type ℓ} (F : K → Type e) {x : K}
  (enter stop : x ≡ x) (f : (i : I) → F (enter i) → F (stop i)) →
  enter ≡ refl → stop ≡ refl → ((v : F x) → f i0 v ≡ v) →
  (v : F x) → f i1 v ≡ v
echo F {x} enter stop f p q old v = sym (cong (λ g → g v) settled) ∙ old v
  where
  settled : f i0 ≡ f i1
  settled = transport (λ j → PathP (λ i → F (p j i) → F (q j i)) (f i0) (f i1)) (λ i → f i)
