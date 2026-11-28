{-# OPTIONS --cubical --safe --guardedness #-}
module ChartNaturalSet where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty.Base as Empty using (⊥)
open import Cubical.Data.List.Base using (List; []; _∷_; length)
open import Cubical.Data.Nat.Base using (ℕ; suc)
import Cubical.Data.Nat.Order as O
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (inl; inr)
open import ChartProofTransformer using (member)

-- Strict order certifies that each event index occurs at most once.
Above : ℕ → List ℕ → Type
Above x xs = (k : ℕ) → member k xs → x O.< k

data Ascending : List ℕ → Type where
  empty : Ascending []
  next : ∀ {x xs} → Above x xs → Ascending xs → Ascending (x ∷ xs)

private
  insert : ℕ → List ℕ → List ℕ
  insert x [] = x ∷ []
  insert x (y ∷ ys) with x O.≟ y
  ... | O.lt _ = x ∷ y ∷ ys
  ... | O.eq _ = y ∷ ys
  ... | O.gt _ = y ∷ insert x ys

  -- Insertion interchanges distinct heads or contracts equal heads.
  into : (k x : ℕ) (xs : List ℕ) → member k (x ∷ xs) → member k (insert x xs)
  into k x [] p = p
  into k x (y ∷ ys) p with x O.≟ y | p
  ... | O.lt _ | h = h
  ... | O.eq equal | inl at-x = inl (at-x ∙ equal)
  ... | O.eq _ | inr h = h
  ... | O.gt _ | inl at-x = inr (into k x ys (inl at-x))
  ... | O.gt _ | inr (inl at-y) = inl at-y
  ... | O.gt _ | inr (inr later) = inr (into k x ys (inr later))

  out : (k x : ℕ) (xs : List ℕ) → member k (insert x xs) → member k (x ∷ xs)
  out k x [] p = p
  out k x (y ∷ ys) p with x O.≟ y
  ... | O.lt _ = p
  ... | O.eq _ = inr p
  ... | O.gt _ with p
  ...   | inl at-y = inr (inl at-y)
  ...   | inr later with out k x ys later
  ...     | inl at-x = inl at-x
  ...     | inr old = inr (inr old)

  above-cons : ∀ {x y ys} → x O.< y → Above x ys → Above x (y ∷ ys)
  above-cons {x} p a k (inl e) = subst (x O.<_) (sym e) p
  above-cons p a k (inr later) = a k later

  insert-sorted : (x : ℕ) {xs : List ℕ} → Ascending xs → Ascending (insert x xs)
  insert-sorted x empty = next (λ _ ()) empty
  insert-sorted x {y ∷ ys} (next above ordered) with x O.≟ y
  ... | O.lt lt = next (above-cons lt (λ k h → O.<-trans lt (above k h))) (next above ordered)
  ... | O.eq _ = next above ordered
  ... | O.gt gt = next (λ k h → above-cons gt above k (out k x ys h)) (insert-sorted x ordered)

  insert-size : (x : ℕ) (xs : List ℕ) → length (insert x xs) O.≤ suc (length xs)
  insert-size x [] = O.≤-refl
  insert-size x (y ∷ ys) with x O.≟ y
  ... | O.lt _ = O.≤-refl
  ... | O.eq _ = O.≤-suc O.≤-refl
  ... | O.gt _ = O.suc-≤-suc (insert-size x ys)

-- The recursion visits the listed events, independently of their spacing.
canonical : List ℕ → List ℕ
canonical [] = []
canonical (x ∷ xs) = insert x (canonical xs)

sorted : (xs : List ℕ) → Ascending (canonical xs)
sorted [] = empty
sorted (x ∷ xs) = insert-sorted x (sorted xs)

size : (xs : List ℕ) → length (canonical xs) O.≤ length xs
size [] = O.≤-refl
size (x ∷ xs) = O.≤-trans (insert-size x (canonical xs)) (O.suc-≤-suc (size xs))

include : (k : ℕ) (xs : List ℕ) → member k xs → member k (canonical xs)
include k (x ∷ xs) (inl e) = into k x (canonical xs) (inl e)
include k (x ∷ xs) (inr h) = into k x (canonical xs) (inr (include k xs h))

reflect : (k : ℕ) (xs : List ℕ) → member k (canonical xs) → member k xs
reflect k (x ∷ xs) h with out k x (canonical xs) h
... | inl at-x = inl at-x
... | inr later = inr (reflect k xs later)

contains : (k : ℕ) (xs : List ℕ) →
  (member k (canonical xs) → member k xs) × (member k xs → member k (canonical xs))
contains k xs = reflect k xs , include k xs

private
  _⊆_ : List ℕ → List ℕ → Type
  xs ⊆ ys = (k : ℕ) → member k xs → member k ys

  minimum : ∀ {x xs} → Above x xs → (k : ℕ) → member k (x ∷ xs) → x O.≤ k
  minimum {x} above k (inl at-x) = subst (x O.≤_) (sym at-x) O.≤-refl
  minimum above k (inr later) = O.<-weaken (above k later)

  drop-head : ∀ {x y xs ys} → x ≡ y → Above x xs → (x ∷ xs) ⊆ (y ∷ ys) → xs ⊆ ys
  drop-head eq above f k h with f k (inr h)
  ... | inl at-y = Empty.rec (O.<→≢ (above k h) (eq ∙ sym at-y))
  ... | inr later = later

-- Two increasing enumerations of the same events agree as ordinary lists.
unique : ∀ {xs ys} → Ascending xs → Ascending ys → xs ⊆ ys → ys ⊆ xs → xs ≡ ys
unique empty empty _ _ = refl
unique empty (next {y} above ys) _ b = Empty.rec (b y (inl refl))
unique (next {x} above xs) empty a _ = Empty.rec (a x (inl refl))
unique (next {x} ax xs) (next {y} ay ys) a b =
  cong₂ _∷_ heads (unique xs ys (drop-head heads ax a) (drop-head (sym heads) ay b))
  where
  heads : x ≡ y
  heads = O.≤-antisym (minimum ax y (b y (inl refl))) (minimum ay x (a x (inl refl)))

ext : (xs ys : List ℕ) → xs ⊆ ys → ys ⊆ xs → canonical xs ≡ canonical ys
ext xs ys a b = unique (sorted xs) (sorted ys)
  (λ k h → include k ys (a k (reflect k xs h)))
  (λ k h → include k xs (b k (reflect k ys h)))

fixed : ∀ {xs} → Ascending xs → canonical xs ≡ xs
fixed {xs} s = unique (sorted xs) s (λ k → reflect k xs) (λ k → include k xs)

idempotent : (xs : List ℕ) → canonical (canonical xs) ≡ canonical xs
idempotent xs = fixed (sorted xs)
