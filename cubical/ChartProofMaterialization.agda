{-# OPTIONS --cubical --safe --guardedness #-}
module ChartProofMaterialization where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Int.Base using (ℤ; pos; _·_)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_; zero-≤; ≤→<)
open import Cubical.Data.Nat.Properties using (discreteℕ; injSuc)
open import Cubical.HITs.S1.Base using (winding; windingℤLoop)
open import Cubical.Relation.Nullary.Base using (yes; no)
import ClockProofTransformer as U
import CircleChartPolicy as C
import ChartProofTransformer as P
open import ChartProofTailData

-- Materialization writes one fallback program and an exact-magnitude
-- branch for each positive winding preceding the supplied cut.
emit : Tail → P.Program
emit (constant z) = P.set z
emit (slope c) = P.linear (U.power c)

emit-law : (d : Tail) (k : ℕ) → P.table (emit d) k ≡ apply d k
emit-law (constant z) k = refl
emit-law (slope c) k = cong (_· pos (suc k))
  (sym (U.computes (U.power c)) ∙ cong winding (U.turns c) ∙ windingℤLoop c)

prefix : (ℕ → ℤ) → ℕ → P.Program → P.Program
prefix t zero fallback = fallback
prefix t (suc n) fallback = P.at (suc n) (P.set (t n)) (prefix t n fallback)

prefix-law : (t : ℕ → ℤ) (n : ℕ) (fallback : P.Program) (k : ℕ) →
  (n ≤ k → P.table fallback k ≡ t k) → P.table (prefix t n fallback) k ≡ t k
prefix-law t zero fallback k outside = outside zero-≤
prefix-law t (suc n) fallback k outside with discreteℕ (suc n) (suc k)
... | yes e = cong t (injSuc e)
... | no neq = prefix-law t n fallback k (λ p → outside (≤→< p (λ e → neq (cong suc e))))

source : ∀ {t} → Bound t → Σ[ p ∈ P.Program ] P.table p ≡ t
source {t} b = prefix t (cut b) (emit (tail b)) , funExt (λ k →
  prefix-law t (cut b) (emit (tail b)) k (λ beyond → emit-law (tail b) k ∙ sym (agrees b k beyond)))

-- Agreement on positive windings reconstructs both the action at
-- reversed coordinates and its law for every pointed change of chart.
installs : (q : C.Policies) (b : Bound (fst C.tables q)) →
  P.policy (fst (source b)) ≡ q
installs q b = sym (P.presentation (fst (source b))) ∙ cong (invEq C.tables) (snd (source b))
  ∙ retEq C.tables q
