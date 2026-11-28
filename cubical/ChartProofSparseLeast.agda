{-# OPTIONS --cubical --safe --guardedness #-}
module ChartProofSparseLeast where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_)
import Cubical.Data.Nat.Order as O
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; length)
open import Cubical.Data.List.Properties using (length++)
open import Cubical.Data.Int.Base using (ℤ)
open import Cubical.Data.Int.Properties using (discreteℤ)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Empty.Base as Empty using (⊥)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Relation.Nullary.Base using (yes; no)
open import ChartProofSparseComparison using (member?; append-left; append-right)
open import ChartProofSparseData
open import ChartProofTailData using (apply)
import ChartTableComparison as Dense
import ChartProofTransformer as P
import CircleChartPolicy as Chart

private
  variable
    t u : ℕ → ℤ

  triples : List ℕ → List ℕ
  triples [] = []
  triples (x ∷ xs) = x ∷ suc x ∷ suc (suc x) ∷ triples xs

  triples-count : (xs : List ℕ) → length (triples xs) ≡ length xs · 3
  triples-count [] = refl
  triples-count (x ∷ xs) = cong (λ m → suc (suc (suc m))) (triples-count xs)

  offsets : (j : ℕ) (xs : List ℕ) → P.member j xs →
    P.member j (triples xs) × P.member (suc j) (triples xs) × P.member (suc (suc j)) (triples xs)
  offsets j (x ∷ xs) (inl p) = inl p , inr (inl (cong suc p)) , inr (inr (inl (cong (λ k → suc (suc k)) p)))
  offsets j (x ∷ xs) (inr in-tail) with offsets j xs in-tail
  ... | m , n , p = inr (inr (inr m)) , inr (inr (inr n)) , inr (inr (inr p))

points : Support t → Support u → List ℕ
points a b = 0 ∷ 1 ∷ triples (events a ++ events b)

point-count : (a : Support t) (b : Support u) →
  length (points a b) ≡ suc (suc ((length (events a) + length (events b)) · 3))
point-count a b = cong (λ n → suc (suc n)) (triples-count (events a ++ events b)
  ∙ cong (_· 3) (length++ (events a) (events b)))

-- The finite search records minimality among its list. The separate window
-- proof below turns this into minimality over all natural winding indices.
private
  On : (t u : ℕ → ℤ) → List ℕ → Type
  On t u xs = ∀ j → P.member j xs → t j ≡ u j

  Prior : (t u : ℕ → ℤ) → List ℕ → ℕ → Type
  Prior t u xs k = ∀ j → j O.< k → P.member j xs → t j ≡ u j

  data Search (t u : ℕ → ℤ) (xs : List ℕ) : Type where
    all : On t u xs → Search t u xs
    found : ∀ k → P.member k xs → (t k ≡ u k → ⊥) → Prior t u xs k → Search t u xs

  prepend : ∀ {x xs k} → (x O.< k → t x ≡ u x) → Prior t u xs k → Prior t u (x ∷ xs) k
  prepend {t = t} {u} {k = k} h before j lt (inl path) =
    subst (λ i → t i ≡ u i) (sym path) (h (subst (λ i → i O.< k) path lt))
  prepend h before j lt (inr mem) = before j lt mem

  scan : (t u : ℕ → ℤ) (xs : List ℕ) → Search t u xs
  scan t u [] = all (λ _ ())
  scan t u (x ∷ xs) with discreteℤ (t x) (u x) | scan t u xs
  ... | yes eq | all rest = all (λ { j (inl p) → subst (λ i → t i ≡ u i) (sym p) eq ; j (inr m) → rest j m })
  ... | yes eq | found k mem no-k before = found k (inr mem) no-k (prepend (λ _ → eq) before)
  ... | no no-x | all rest = found x (inl refl) no-x (prepend (λ lt → Empty.rec (O.¬m<m lt)) (λ j _ → rest j))
  ... | no no-x | found k mem no-k before with O.splitℕ-< x k
  ...   | inl lt = found x (inl refl) no-x (prepend (λ self → Empty.rec (O.¬m<m self)) (λ j j<x → before j (O.<-trans j<x lt)))
  ...   | inr le = found k (inr mem) no-k (prepend (λ x<k → Empty.rec (O.<-asym x<k le)) before)

module Completeness {t u : ℕ → ℤ} (a : Support t) (b : Support u) where
  private
    xs = events a
    ys = events b
    ks = xs ++ ys
    probes = points a b
    Through : ℕ → Type
    Through j = (k : ℕ) → k O.≤ j → P.member k probes → t k ≡ u k

    -- If a window misses every exception, its first two equal measurements
    -- determine the third by signed-increment cancellation.
    regular : ∀ j → (P.member j ks → ⊥) →
      (t j ≡ apply (fallback a) j) × (u j ≡ apply (fallback b) j)
    regular j absent = outside a j (λ m → absent (append-left j xs ys m)) ,
      outside b j (λ m → absent (append-right j xs ys m))

    step : ∀ n → Through (suc (suc n)) → t n ≡ u n → t (suc n) ≡ u (suc n) →
      t (suc (suc n)) ≡ u (suc (suc n))
    step n ok one two with member? n ks | member? (suc n) ks | member? (suc (suc n)) ks
    ... | yes h | _ | _ = ok _ O.≤-refl (inr (inr (snd (snd (offsets n ks h)))))
    ... | no _ | yes h | _ = ok _ O.≤-refl (inr (inr (fst (snd (offsets (suc n) ks h)))))
    ... | no _ | no _ | yes h = ok _ O.≤-refl (inr (inr (fst (offsets (suc (suc n)) ks h))))
    ... | no a₀ | no a₁ | no a₂ = fst r₂ ∙ Dense.two-samples-global (fallback a) (fallback b) n
      (sym (fst r₀) ∙ one ∙ snd r₀) (sym (fst r₁) ∙ two ∙ snd r₁) (suc (suc n)) ∙ sym (snd r₂)
      where
      r₀ = regular n a₀
      r₁ = regular (suc n) a₁
      r₂ = regular (suc (suc n)) a₂

    window : ∀ n → Through (suc n) → (t n ≡ u n) × (t (suc n) ≡ u (suc n))
    window zero ok = ok 0 O.≤-sucℕ (inl refl) , ok 1 O.≤-refl (inr (inl refl))
    window (suc n) ok with window n (λ k le → ok k (O.≤-suc le))
    ... | one , two = two , step n ok one two

    at : ∀ k → Through k → t k ≡ u k
    at zero ok = ok zero O.≤-refl (inl refl)
    at (suc n) ok = snd (window n ok)

  complete : On t u probes → t ≡ u
  complete ok = funExt (λ k → at k (λ j _ → ok j))

  least : ∀ k → Prior t u probes k → Dense.Below t u k
  least k before j lt = at j (λ i le → before i (O.≤<-trans le lt))

data Result (t u : ℕ → ℤ) (probes : List ℕ) (Goal : Type) : Type where
  agreement : Goal → Result t u probes Goal
  least-difference : (k : ℕ) → P.member k probes → (t k ≡ u k → ⊥) →
    Dense.Below t u k → Result t u probes Goal

compare : (a : Support t) (b : Support u) → Result t u (points a b) (t ≡ u)
compare {t} {u} a b with scan t u (points a b)
... | all ok = agreement (Completeness.complete a b ok)
... | found k h neq before = least-difference k h neq (Completeness.least a b k before)

compare-policy : (p q : P.Program) (a : Support (P.table p)) (b : Support (P.table q)) →
  Result (P.table p) (P.table q) (points a b) (P.policy p ≡ P.policy q)
compare-policy p q a b with compare a b
... | agreement path = agreement (sym (P.presentation p) ∙ cong (invEq Chart.tables) path ∙ P.presentation q)
... | least-difference k h neq before = least-difference k h neq before
