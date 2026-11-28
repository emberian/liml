{-# OPTIONS --cubical --safe --guardedness #-}
module ChartProofTransformer where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (secEq; invEq)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; -_; _·_; abs)
open import Cubical.Data.Int.Properties using (abs-; -DistR·)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Nat.Properties using (discreteℕ; injSuc)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary.Base using (Dec; yes; no)
import ClockProofTransformer as Uniform
import CircleChartPolicy as Chart

-- These operations are available after the receiving environment
-- identifies the measured clock with a pointed circle. A change of
-- orientation is allowed between any two installations.
data Program : Type where
  linear : Uniform.Program → Program
  set : ℤ → Program
  at : ℕ → Program → Program → Program
  compose : Program → Program → Program

private
  pick : ∀ {ℓ} {A : Type ℓ} {B : Type} → Dec B → A → A → A
  pick (yes _) a b = a
  pick (no _) a b = b

eval : Program → ℤ → ℤ
eval (linear f) n = Uniform.score f · n
eval (set k) n = Chart.install (λ _ → k) n
eval (at m f g) n = pick (discreteℕ m (abs n)) (eval f n) (eval g n)
eval (compose f g) n = eval g (eval f n)

private
  pick-flips : ∀ {B : Type} (d : Dec B) {a b c e : ℤ} → a ≡ - c → b ≡ - e →
    pick d a b ≡ - pick d c e
  pick-flips (yes _) h _ = h
  pick-flips (no _) _ h = h

odd : (f : Program) → Chart.Odd (eval f)
odd (linear f) n = sym (-DistR· (Uniform.score f) n)
odd (set k) = Chart.symmetry (λ _ → k)
odd (at m f g) n = cong (λ r → pick (discreteℕ m r) (eval f (- n)) (eval g (- n))) (abs- n)
  ∙ pick-flips (discreteℕ m (abs n)) (odd f n) (odd g n)
odd (compose f g) n = cong (eval g) (odd f n) ∙ odd g (eval f n)

policy : Program → Chart.Policies
policy f = eval f , Chart.covariant (eval f) (odd f)

table : Program → ℕ → ℤ
table f = fst Chart.tables (policy f)

-- Membership of the semantic table determines the whole installed
-- policy, including its law under every admissible change of chart.
presentation : (f : Program) → invEq Chart.tables (table f) ≡ policy f
presentation f = retEq Chart.tables (policy f)
  where open import Cubical.Foundations.Equiv using (retEq)

-- Any externally supplied chart policy is realized by finite source on
-- any specified finite selection of magnitudes. Index k is magnitude k+1.
near : (ℕ → ℤ) → List ℕ → Program → Program
near t [] fallback = fallback
near t (k ∷ ks) fallback = at (suc k) (set (t k)) (near t ks fallback)

member : ℕ → List ℕ → Type
member k [] = ⊥
member k (j ∷ js) = (k ≡ j) ⊎ member k js

interpolate : (t : ℕ → ℤ) (ks : List ℕ) (fallback : Program) (k : ℕ) →
  member k ks → table (near t ks fallback) k ≡ t k
interpolate t [] fallback k ()
interpolate t (j ∷ js) fallback k h = choose (discreteℕ (suc j) (suc k)) h
  where
  choose : (d : Dec (suc j ≡ suc k)) → member k (j ∷ js) →
    pick d (t j) (table (near t js fallback) k) ≡ t k
  choose (yes e) _ = cong t (injSuc e)
  choose (no neq) (inl eq) = Empty.rec (neq (cong suc (sym eq)))
  choose (no _) (inr rest) = interpolate t js fallback k rest

interpolate-reverse : (t : ℕ → ℤ) (ks : List ℕ) (fallback : Program) (k : ℕ) →
  member k ks → eval (near t ks fallback) (negsuc k) ≡ - t k
interpolate-reverse t ks fallback k h = odd (near t ks fallback) (pos (suc k))
  ∙ cong -_ (interpolate t ks fallback k h)
