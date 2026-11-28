{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRegraftChange where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; fiber; invEq; invEquiv; secEq; retEq; isEquiv)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; Σ-cong-equiv-snd)
open import Cubical.Functions.Embedding using (isEmbedding; PathP≡fibCong)
import GenerativeRegraftUniversality
import GenerativeRegraftObservation

private
  module V = GenerativeRegraftUniversality.Family
  module Outcome = GenerativeRegraftObservation.Captures

matching : ∀ {a b c d} {A : Type a} {B : Type b} {C : Type c} {D : Type d}
  (domain : A ≃ B) (codomain : C ≃ D) (f : A → C) (g : B → D)
  (square : (u : A) → fst codomain (f u) ≡ g (fst domain u)) (v : C) →
  fiber f v ≃ fiber g (fst codomain v)
matching domain codomain f g square v = Σ-cong-equiv-snd (λ u → congEquiv codomain
  ∙ₑ pathToEquiv (λ i → square u i ≡ fst codomain v))
  ∙ₑ Σ-cong-equiv-fst {B = λ u → g u ≡ fst codomain v} domain

module Change {ℓ} {X Y : Type ℓ} (f : X → Y) where
  module At (x y : X) where
    Before = V.Merges X x y
    After = V.Merges Y (f x) (f y)
    before = V.represents X x y
    after = V.represents Y (f x) (f y)

    push : Before → After
    push m = invEq after (cong f (fst before m))

    compared : (m : Before) → fst after (push m) ≡ cong f (fst before m)
    compared m = secEq after (cong f (fst before m))

    -- This compares the fibers of the actual saved-union operation to
    -- fibers of the action on paths. Both sides retain equality to the
    -- *chosen* new receipt, including its higher comparison.
    fibers : (m : After) → fiber push m ≃ fiber (cong f) (fst after m)
    fibers = matching before after push (cong f) compared

    lifts : (m : After) → fiber push m ≃
      PathP (λ i → fiber f (fst after m i)) (x , refl) (y , refl)
    lifts m = fibers m ∙ₑ pathToEquiv (sym (PathP≡fibCong {f = f} (fst after m)))

    -- A target observation pulled back to the old cut pays exactly
    -- the same transported result at a source merge and its push.
    observe : ∀ {r} (R : Y → Type r) (u : R (f x)) (m : Before) →
      Outcome.Results.follow Y (f x) R u (f y) (push m)
      ≡ Outcome.Results.follow X x (λ t → R (f t)) u y m
    observe R u m = cong (λ p → subst R p u) (compared m)

  faithful : isEmbedding f → (x y : X) → isEquiv (At.push x y)
  faithful emb x y .isEquiv.equiv-proof m = isOfHLevelRespectEquiv 0
    (invEquiv (At.fibers x y m)) (isEquiv.equiv-proof (emb x y) (fst (At.after x y) m))

  necessary : ((x y : X) → isEquiv (At.push x y)) → isEmbedding f
  necessary unique x y .isEquiv.equiv-proof p = subst (λ q → isContr (fiber (cong f) q))
    (secEq after p) (isOfHLevelRespectEquiv 0 (At.fibers x y m)
      (isEquiv.equiv-proof (unique x y) m))
    where
    after = At.after x y
    m = invEq after p

identity : ∀ {ℓ} {X : Type ℓ} {x y : X} (m : V.Merges X x y) →
  Change.At.push (λ t → t) x y m ≡ m
identity {X = X} {x} {y} m = retEq (V.represents X x y) m

compose : ∀ {ℓ} {X Y Z : Type ℓ} (f : X → Y) (g : Y → Z) (x y : X) (m : V.Merges X x y) →
  Change.At.push g (f x) (f y) (Change.At.push f x y m)
  ≡ Change.At.push (λ t → g (f t)) x y m
compose f g x y m = cong (λ p → invEq (V.represents _ (g (f x)) (g (f y))) (cong g p))
  (Change.At.compared f x y m)
