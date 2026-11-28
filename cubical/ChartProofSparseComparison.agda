{-# OPTIONS --cubical --safe --guardedness #-}
module ChartProofSparseComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Properties using (discreteℕ; max)
import Cubical.Data.Nat.Order as O
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; length)
open import Cubical.Data.List.Properties using (length++)
open import Cubical.Data.Int.Base using (ℤ)
open import Cubical.Data.Int.Properties using (discreteℤ)
open import Cubical.Data.Empty.Base as Empty using (⊥)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Relation.Nullary.Base using (Dec; yes; no)
import CircleChartPolicy as Chart
import ChartProofTransformer as P
open import ChartProofSparseData
open import ChartProofTailData using (apply)
open import ChartTableComparison using (two-samples-global)

private
  variable
    t u : ℕ → ℤ

  -- Compute a fresh pair by folding the event list once. The search never
  -- visits the intervening winding numbers.
  fresh : List ℕ → ℕ
  fresh [] = 0
  fresh (k ∷ ks) = max (suc k) (fresh ks)

  before : ∀ k ks → P.member k ks → k O.< fresh ks
  before k [] ()
  before k (j ∷ js) (inl e) = subst (λ i → i O.< max (suc j) (fresh js)) (sym e) (O.left-≤-max {m = suc j} {n = fresh js})
  before k (j ∷ js) (inr h) = O.<≤-trans (before k js h) O.right-≤-max

member? : (k : ℕ) (ks : List ℕ) → Dec (P.member k ks)
member? k [] = no (λ ())
member? k (j ∷ js) with discreteℕ k j
... | yes e = yes (inl e)
... | no miss with member? k js
...   | yes h = yes (inr h)
...   | no rest = no (λ { (inl e) → miss e ; (inr h) → rest h })

append-left : ∀ k xs ys → P.member k xs → P.member k (xs ++ ys)
append-left k [] ys ()
append-left k (x ∷ xs) ys (inl p) = inl p
append-left k (x ∷ xs) ys (inr h) = inr (append-left k xs ys h)

append-right : ∀ k xs ys → P.member k ys → P.member k (xs ++ ys)
append-right k [] ys h = h
append-right k (x ∷ xs) ys h = inr (append-right k xs ys h)

observations : Support t → Support u → List ℕ
observations a b = n ∷ suc n ∷ ks
  where
  ks = events a ++ events b
  n = fresh ks

observation-count : (a : Support t) (b : Support u) →
  length (observations a b) ≡ suc (suc (length (events a) + length (events b)))
observation-count a b = cong (λ n → suc (suc n)) (length++ (events a) (events b))

-- A refusal includes the replayable winding and its membership in the
-- published observation list. A caller can replace the positive result
-- while retaining the same observation certificate.
data Check (t u : ℕ → ℤ) (points : List ℕ) (Goal : Type) : Type where
  agree : Goal → Check t u points Goal
  differ : (k : ℕ) → P.member k points → (t k ≡ u k → ⊥) → Check t u points Goal

map-agreement : ∀ {points A B} → (A → B) → Check t u points A → Check t u points B
map-agreement f (agree h) = agree (f h)
map-agreement f (differ k member neq) = differ k member neq

private
  On : (t u : ℕ → ℤ) → List ℕ → Type
  On t u ks = (k : ℕ) → P.member k ks → t k ≡ u k

  scan : (t u : ℕ → ℤ) (ks : List ℕ) → Check t u ks (On t u ks)
  scan t u [] = agree (λ _ ())
  scan t u (x ∷ xs) with discreteℤ (t x) (u x)
  ... | no neq = differ x (inl refl) neq
  ... | yes head with scan t u xs
  ...   | differ k h neq = differ k (inr h) neq
  ...   | agree tail = agree λ { k (inl h) → subst (λ j → t j ≡ u j) (sym h) head ; k (inr h) → tail k h }

determine : (a : Support t) (b : Support u) → On t u (observations a b) → t ≡ u
determine {t} {u} a b matches = funExt at
  where
  xs = events a
  ys = events b
  ks = xs ++ ys
  n = fresh ks

  point : (j : ℕ) → (P.member j ks → ⊥) → t j ≡ u j → apply (fallback a) j ≡ apply (fallback b) j
  point j absent equal = sym (outside a j (λ h → absent (append-left j xs ys h))) ∙
    equal ∙ outside b j (λ h → absent (append-right j xs ys h))

  tails : (j : ℕ) → apply (fallback a) j ≡ apply (fallback b) j
  tails = two-samples-global (fallback a) (fallback b) n
    (point n (λ h → O.¬m<m (before n ks h)) (matches n (inl refl)))
    (point (suc n) (λ h → O.<-asym (before (suc n) ks h) O.≤-sucℕ) (matches (suc n) (inr (inl refl))))

  at : (k : ℕ) → t k ≡ u k
  at k with member? k ks
  ... | yes h = matches k (inr (inr h))
  ... | no absent = outside a k (λ h → absent (append-left k xs ys h)) ∙ tails k ∙
    sym (outside b k (λ h → absent (append-right k xs ys h)))

compare : (a : Support t) (b : Support u) → Check t u (observations a b) (t ≡ u)
compare {t} {u} a b = map-agreement (determine a b) (scan t u (observations a b))

compare-policy : (p q : P.Program) (a : Support (P.table p)) (b : Support (P.table q)) →
  Check (P.table p) (P.table q) (observations a b) (P.policy p ≡ P.policy q)
compare-policy p q a b = map-agreement
  (λ h → sym (P.presentation p) ∙ cong (invEq Chart.tables) h ∙ P.presentation q) (compare a b)
