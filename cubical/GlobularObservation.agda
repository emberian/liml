{-# OPTIONS --cubical --safe --guardedness #-}
module GlobularObservation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ-contractFst)

-- A boundary remembers both ends in each dimension. A two-dimensional
-- observation is a path between parallel paths with both endpoints fixed.
mutual
  Boundary : ∀ {ℓ} → ℕ → Type ℓ → Type ℓ
  Boundary zero X = Unit*
  Boundary (suc n) X = Σ[ b ∈ Boundary n X ] (Cell n X b × Cell n X b)

  Cell : ∀ {ℓ} (n : ℕ) (X : Type ℓ) → Boundary n X → Type ℓ
  Cell zero X _ = X
  Cell (suc n) X (b , u , v) = u ≡ v

mutual
  image : ∀ {ℓ ℓ′} {X : Type ℓ} {Y : Type ℓ′} (n : ℕ) → (X → Y) → Boundary n X → Boundary n Y
  image zero f _ = tt*
  image (suc n) f (b , u , v) = image n f b , act n f b u , act n f b v

  act : ∀ {ℓ ℓ′} {X : Type ℓ} {Y : Type ℓ′} (n : ℕ) (f : X → Y) (b : Boundary n X) →
    Cell n X b → Cell n Y (image n f b)
  act zero f _ = f
  act (suc n) f (b , _ , _) = cong (act n f b)

-- The chart may be a set even when its interpretation has arbitrarily
-- high paths. Once a generated cell closes the boundary in the chart,
-- retaining an externally supplied observation amounts precisely to an
-- equality in the interpretation, one dimension higher.
cell-set : ∀ {ℓ} {X : Type ℓ} → isSet X → (n : ℕ) (b : Boundary n X) → isSet (Cell n X b)
cell-set h zero b = h
cell-set h (suc n) (b , u , v) = isProp→isSet (cell-set h n b u v)

retain : ∀ {ℓ ℓ′} {X : Type ℓ} {Y : Type ℓ′} (f : X → Y) (h : isSet X)
  (n : ℕ) (b : Boundary (suc n) X) (written : Cell (suc n) X b)
  (observed : Cell (suc n) Y (image (suc n) f b)) →
  fiber (act (suc n) f b) observed ≃ (act (suc n) f b written ≡ observed)
retain f h n (b , u , v) written observed =
  Σ-contractFst (written , cell-set h n b u v written)

-- Identity acts on each boundary and its displayed cells together.
-- Retaining the boundary path allows pointwise semantic quotation to
-- lift to arbitrary dimensions without postulating strict functoriality.
mutual
  id-boundary : ∀ {ℓ} {X : Type ℓ} (n : ℕ) (b : Boundary n X) → image n (λ x → x) b ≡ b
  id-boundary zero _ = refl
  id-boundary (suc n) (b , u , v) i = id-boundary n b i , id-cell n b u i , id-cell n b v i

  id-cell : ∀ {ℓ} {X : Type ℓ} (n : ℕ) (b : Boundary n X) (x : Cell n X b) →
    PathP (λ i → Cell n X (id-boundary n b i)) (act n (λ y → y) b x) x
  id-cell zero _ _ = refl
  id-cell (suc n) (b , u , v) e i j = id-cell n b (e j) i
