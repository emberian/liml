{-# OPTIONS --cubical --safe --guardedness #-}
module RelationPathOps where

open import Cubical.Foundations.Prelude

private
  variable
    a b c d e f : Level
    X : Type a
    Y : Type b

-- The lower and upper edges must be the compositions in the two original
-- interpretations of identity terms. Fill over their chosen composition
-- squares so the boundary holds by computation.
compose : (R : X → Y → Type c)
  {x₀ x₁ x₂ : X} {y₀ y₁ y₂ : Y}
  (p : x₀ ≡ x₁) (p′ : x₁ ≡ x₂) (q : y₀ ≡ y₁) (q′ : y₁ ≡ y₂)
  {r₀ : R x₀ y₀} {r₁ : R x₁ y₁} {r₂ : R x₂ y₂}
  → PathP (λ i → R (p i) (q i)) r₀ r₁
  → PathP (λ i → R (p′ i) (q′ i)) r₁ r₂
  → PathP (λ i → R ((p ∙ p′) i) ((q ∙ q′) i)) r₀ r₂
compose R p p′ q q′ {r₀} h h′ i =
  comp (λ j → R (compPath-filler p p′ j i) (compPath-filler q q′ j i))
       (λ j → λ { (i = i0) → r₀ ; (i = i1) → h′ j })
       (h i)

module _ (R : X → Y → Type c) (B : X → Type d) (C : Y → Type e)
         (S : (x : X) (y : Y) → R x y → B x → C y → Type f) where
  move : {x₀ x₁ : X} {y₀ y₁ : Y}
         (p : x₀ ≡ x₁) (q : y₀ ≡ y₁) {r₀ : R x₀ y₀} {r₁ : R x₁ y₁}
         (r : PathP (λ i → R (p i) (q i)) r₀ r₁)
         (t : B x₀) (u : C y₀) → S x₀ y₀ r₀ t u
         → S x₁ y₁ r₁ (subst B p t) (subst C q u)
  move p q r t u = transport (λ i → S (p i) (q i) (r i)
                                      (subst-filler B p t i) (subst-filler C q u i))

  -- Transport along a reflexive path has a specified computation path
  -- in ReflectedCalculus. This cube uses precisely substRefl on each side.
  move-refl : {x : X} {y : Y} (r : R x y) (t : B x) (u : C y) (v : S x y r t u)
            → PathP (λ i → S x y r (substRefl {B = B} t i) (substRefl {B = C} u i))
                    (move refl refl refl t u v) v
  move-refl {x} {y} r t u v i =
    transp (λ j → S x y r (transp (λ _ → B x) (i ∨ ~ j) t)
                           (transp (λ _ → C y) (i ∨ ~ j) u)) i v

  move-square : {x₀ x₁ : X} {y₀ y₁ : Y} {p p′ : x₀ ≡ x₁} {q q′ : y₀ ≡ y₁}
    {r₀ : R x₀ y₀} {r₁ : R x₁ y₁}
    {h : PathP (λ i → R (p i) (q i)) r₀ r₁} {h′ : PathP (λ i → R (p′ i) (q′ i)) r₀ r₁}
    (P : p ≡ p′) (Q : q ≡ q′)
    (H : PathP (λ i → PathP (λ j → R (P i j) (Q i j)) r₀ r₁) h h′)
    (t : B x₀) (u : C y₀) (v : S x₀ y₀ r₀ t u) →
    PathP (λ i → S x₁ y₁ r₁ (subst B (P i) t) (subst C (Q i) u))
          (move p q h t u v) (move p′ q′ h′ t u v)
  move-square P Q H t u v i = move (P i) (Q i) (H i) t u v
