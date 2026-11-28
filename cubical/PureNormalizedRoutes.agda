{-# OPTIONS --cubical --safe --guardedness #-}
module PureNormalizedRoutes where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; assoc; rUnit; lUnit; symDistr)
import DependentSyntax
import PureConversionNormalization
import PresentedPureConversion

-- Flattening preserves the path in the free, untruncated presentation itself.
-- Thus any observer of that presentation, including the reduction-site clock,
-- can use the normalization, even if it distinguishes equal semantic results.
module At {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) where
  open DependentSyntax.Language X F
  module N = PureConversionNormalization.Normalization X F
  module P = PresentedPureConversion.Present X F
  module I = N.I
  open N using (Node; Walk; Relation; Signed; nil; _▹_; forward; backward; _++_)
  private variable G D : Type ℓ

  step : {A : Fam G} {x y : Node G A} (e : N.Sign Relation x y) → P.node (snd x) ≡ P.node (snd y)
  step e = P.present (N.quote-step e)

  route : {A : Fam G} {x y : Node G A} (xs : Walk Relation x y) → P.node (snd x) ≡ P.node (snd y)
  route xs = P.present (N.readback xs)

  append : {A : Fam G} {x y z : Node G A} (xs : Walk Relation x y) (ys : Walk Relation y z) →
    route (xs ++ ys) ≡ route xs ∙ route ys
  append nil ys = lUnit (route ys)
  append (e ▹ xs) ys = cong (step e ∙_) (append xs ys) ∙ assoc (step e) (route xs) (route ys)

  flip : {A : Fam G} {x y : Node G A} (e : N.Sign Relation x y) → step (N.invert e) ≡ sym (step e)
  flip (forward e) = refl
  flip (backward e) = refl

  reverse : {A : Fam G} {x y z : Node G A} (xs : Walk Relation x y) (ys : Walk Relation x z) →
    route (N.rev-onto xs ys) ≡ sym (route xs) ∙ route ys
  reverse nil ys = lUnit (route ys)
  reverse (e ▹ xs) ys = reverse xs (N.invert e ▹ ys) ∙
    cong (λ p → sym (route xs) ∙ p ∙ route ys) (flip e) ∙
    assoc (sym (route xs)) (sym (step e)) (route ys) ∙
    cong (_∙ route ys) (sym (symDistr (step e) (route xs)))

  map-one : {A : Fam G} {x y : Node G A} {s : D → G} (σ : Sub D G s) (e : N.Sign Relation x y) →
    step (N.map-step σ e) ≡ cong (P.change σ) (step e)
  map-one σ (forward e) = refl
  map-one σ (backward e) = refl

  map-route : {A : Fam G} {x y : Node G A} {s : D → G} (σ : Sub D G s) (xs : Walk Relation x y) →
    route (N.map-chain σ xs) ≡ cong (P.change σ) (route xs)
  map-route σ nil = refl
  map-route σ (e ▹ xs) = cong₂ _∙_ (map-one σ e) (map-route σ xs) ∙ sym (cong-∙ (P.change σ) (step e) (route xs))

  private
    Preserved : I.Motive
    Preserved e = route (N.flatten e) ≡ P.present e

    preservation : I.Algebra Preserved
    I.Algebra.unit-case preservation a = refl
    I.Algebra.inv-case preservation e p = reverse (N.flatten e) nil ∙ sym (rUnit (sym (route (N.flatten e)))) ∙ cong sym p
    I.Algebra.seq-case preservation e f p q = append (N.flatten e) (N.flatten f) ∙ cong₂ _∙_ p q
    I.Algebra.sub-case preservation σ e p = map-route σ (N.flatten e) ∙ cong (cong (P.change σ)) p
    I.Algebra.primitive-case preservation e h = cong route (N.Normalized.atom (N.normalize e) h) ∙ sym (rUnit (P.present e))

  preserve : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} (e : Conv G a b) →
    P.present (N.readback (N.flatten e)) ≡ P.present e
  preserve = I.fold preservation
