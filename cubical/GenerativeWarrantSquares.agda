{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeWarrantSquares where

open import Cubical.Foundations.Prelude

-- The first coordinate selects the current return value, which may move
-- while the other two coordinates relate the written and opened fibers.
-- A projection or an application reads the opened fiber and returns to
-- the original written family. Its arriving value crosses the whole
-- reverse key conversion after closing the new fiber.
close-return : ∀ {ℓ} (Q : (z i j : I) → Type ℓ) (h : (z : I) → Q z i1 (~ z)) →
  PathP (λ z → Q z i0 i1)
    (transport (λ i → Q i0 (~ i) i1) (h i0))
    (transport (λ j → Q i1 i0 j) (transport (λ i → Q i1 (~ i) i0) (h i1)))
close-return Q h = subst (λ v → PathP (λ z → Q z i0 i1) v end) (transportRefl _) line
  where
  end = transport (λ j → Q i1 i0 j) (transport (λ i → Q i1 (~ i) i0) (h i1))
  line : PathP (λ z → Q z i0 i1) (transport refl (transport (λ i → Q i0 (~ i) i1) (h i0))) end
  line z = transport (λ j → Q z i0 (~ z ∨ j))
    (transport (λ i → Q z (~ i) (~ z)) (h z))

-- Pairing opens the fiber in the opposite direction. Its second field
-- began at the old key, and closing the square first converts that
-- evidence to the arriving written key and then opens the new fiber.
open-field : ∀ {ℓ} (Q : (z i j : I) → Type ℓ) (h : (z : I) → Q z i0 i0) →
  PathP (λ z → Q z i1 z)
    (transport (λ i → Q i0 i i0) (h i0))
    (transport (λ i → Q i1 i i1) (transport (λ j → Q i1 i0 j) (h i1)))
open-field Q h = subst (λ v → PathP (λ z → Q z i1 z) v end)
  (cong (transport (λ i → Q i0 i i0)) (transportRefl _)) line
  where
  end = transport (λ i → Q i1 i i1) (transport (λ j → Q i1 i0 j) (h i1))
  line : PathP (λ z → Q z i1 z) (transport (λ i → Q i0 i i0) (transport refl (h i0))) end
  line z = transport (λ i → Q z i z)
    (transport (λ j → Q z i0 (z ∧ j)) (h z))
