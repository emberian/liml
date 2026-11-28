{-# OPTIONS --cubical --safe --guardedness #-}
module ChartProjectedComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base as N using (ℕ; zero; suc)
open import Cubical.Data.Nat.Properties using (max; +-suc)
open import Cubical.Data.Nat.Order as O using (_≤_)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; abs; -_; _·_)
open import Cubical.Data.Int.Properties using (·Comm; ·IdR; pos·pos; negsuc·pos; -Cancel'')
open import Cubical.Data.Bool using (Bool; not; notnot; _≟_)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Relation.Nullary.Base using (Dec)
import RequestClockSheetGrowth as G
import ChartProofTransformer as P
import ChartProofTails as B
import ChartTableComparison as Check
import CircleChartPolicy as Chart

-- A projected editor spends the parity of its output clock. Moving the
-- input two turns changes a linear output by twice its slope, including
-- negative slopes. Either orientation therefore gives the same period.
private
  mirror : (n : ℕ) → G.odd (negsuc n) ≡ G.odd (pos (suc n))
  mirror zero = refl
  mirror (suc n) = cong not (mirror n)

  ignores-sign : (z : ℤ) → G.odd (- z) ≡ G.odd z
  ignores-sign (pos zero) = refl
  ignores-sign (pos (suc n)) = mirror n
  ignores-sign (negsuc n) = sym (mirror n)

  twice : (a n : ℕ) → G.odd (pos (a N.+ (a N.+ n))) ≡ G.odd (pos n)
  twice zero n = refl
  twice (suc a) n = cong (λ x → G.odd (pos (suc x))) (+-suc a (a N.+ n))
    ∙ notnot (G.odd (pos (a N.+ (a N.+ n)))) ∙ twice a n

  linear : (c : ℤ) (n : ℕ) → G.odd (c · pos n) ≡ G.odd (pos (n N.· abs c))
  linear (pos m) n = cong G.odd (·Comm (pos m) (pos n) ∙ sym (pos·pos n m))
  linear (negsuc m) n = cong G.odd (negsuc·pos m n) ∙ ignores-sign (pos (suc m) · pos n)
    ∙ linear (pos (suc m)) n

  period : (tail : B.Tail) (k : ℕ) →
    G.odd (B.apply tail (suc (suc k))) ≡ G.odd (B.apply tail k)
  period (B.constant c) k = refl
  period (B.slope c) k = linear c (suc (suc (suc k))) ∙ twice (abs c) (suc k N.· abs c)
    ∙ sym (linear c (suc k))

visible : P.Program → ℕ → Bool
visible p k = G.odd (P.table p k)

orientation-invariant : (e : Chart.Chart) (z : ℤ) → G.odd (Chart.induced e z) ≡ G.odd z
orientation-invariant e z with Chart.direction e
... | inl h = cong G.odd (Chart.action e z ∙ cong (z ·_) h ∙ ·IdR z)
... | inr h = cong G.odd (Chart.action e z ∙ cong (z ·_) h ∙ ·Comm z (negsuc 0)) ∙ ignores-sign z

private
  periodic : (p : P.Program) (k : ℕ) → B.cut (B.bound p) ≤ k →
    visible p (suc (suc k)) ≡ visible p k
  periodic p k after = cong G.odd (B.agrees cert (suc (suc k)) (O.≤-suc (O.≤-suc after)))
    ∙ period (B.tail cert) k ∙ sym (cong G.odd (B.agrees cert k after))
    where cert = B.bound p

-- For any discrete output, the two samples at a common cut determine
-- every subsequent observation when both programs have period two.
compare-periodic : ∀ {A : Type} → ((x y : A) → Dec (x ≡ y)) →
  (t u : ℕ → A) (cut : ℕ) →
  ((k : ℕ) → cut ≤ k → t (suc (suc k)) ≡ t k) →
  ((k : ℕ) → cut ≤ k → u (suc (suc k)) ≡ u k) →
  Check.Check t u (suc (suc cut)) (t ≡ u)
compare-periodic dec t u cut step-t step-u = Check.map-agreement (λ h → funExt (all h))
  (Check.scan dec t u (suc (suc cut)))
  where
  beyond : Check.Below t u (suc (suc cut)) → (d : ℕ) → t (d N.+ cut) ≡ u (d N.+ cut)
  beyond h zero = h cut O.≤-sucℕ
  beyond h (suc zero) = h (suc cut) O.≤-refl
  beyond h (suc (suc d)) = step-t (d N.+ cut) O.≤SumRight ∙ beyond h d
    ∙ sym (step-u (d N.+ cut) O.≤SumRight)

  all : Check.Below t u (suc (suc cut)) → (k : ℕ) → t k ≡ u k
  all h k with O.splitℕ-< k cut
  ... | inl before = h k (O.≤-suc (O.≤-suc before))
  ... | inr (d , eq) = subst (λ j → t j ≡ u j) eq (beyond h d)

OnAllWindings : P.Program → P.Program → Type
OnAllWindings p q = (z : ℤ) → G.odd (P.eval p z) ≡ G.odd (P.eval q z)

compare : (p q : P.Program) → Check.Check (visible p) (visible q) (Check.limit (B.bound p) (B.bound q))
  (OnAllWindings p q)
compare p q = Check.map-agreement oriented
  (compare-periodic _≟_ (visible p) (visible q) (max (B.cut (B.bound p)) (B.cut (B.bound q)))
    (λ k h → periodic p k (O.≤-trans O.left-≤-max h))
    (λ k h → periodic q k (O.≤-trans O.right-≤-max h)))
  where
  zero-law : (r : P.Program) → P.eval r (pos zero) ≡ pos zero
  zero-law r = -Cancel'' (P.eval r (pos zero)) (P.odd r (pos zero))

  forward : (r : P.Program) (k : ℕ) → G.odd (P.eval r (negsuc k)) ≡ visible r k
  forward r k = cong G.odd (P.odd r (pos (suc k))) ∙ ignores-sign (P.table r k)

  oriented : visible p ≡ visible q → OnAllWindings p q
  oriented h (pos zero) = cong G.odd (zero-law p ∙ sym (zero-law q))
  oriented h (pos (suc k)) = funExt⁻ h k
  oriented h (negsuc k) = forward p k ∙ funExt⁻ h k ∙ sym (forward q k)
