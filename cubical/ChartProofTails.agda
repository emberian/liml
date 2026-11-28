{-# OPTIONS --cubical --safe --guardedness #-}
module ChartProofTails where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base as N using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Properties using (discreteℕ)
open import Cubical.Data.Nat.Order using (_≤_; ≤SumLeft; ≤SumRight; ≤-trans; ¬m<m)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; _·_; -_)
open import Cubical.Data.Int.Properties using (pos·pos; negsuc·pos; -DistL·; ·Assoc)
open import Cubical.Relation.Nullary.Base using (yes; no)
import Cubical.Data.Empty as Empty
import ClockProofTransformer as U
import ChartProofTransformer as P
open import ChartProofTailData public

private
  neg : Tail → Tail
  neg (constant c) = constant (- c)
  neg (slope c) = slope (- c)

  negate : ∀ b k → - apply b k ≡ apply (neg b) k
  negate (constant c) k = refl
  negate (slope c) k = -DistL· c (pos (suc k))

  -- A nonzero inner slope visits magnitude (m+1)(k+1). Its index
  -- is at least k, so composition can reuse the outer program's cutoff.
  index : ℕ → ℕ → ℕ
  index m k = k + (m N.· suc k)

  product : ∀ m k → pos (suc m) · pos (suc k) ≡ pos (suc (index m k))
  product m k = sym (pos·pos (suc m) (suc k))

  stretch : ℕ → Tail → Tail
  stretch m (constant c) = constant c
  stretch m (slope c) = slope (c · pos (suc m))

  scaled : ∀ m k b → apply b (index m k) ≡ apply (stretch m b) k
  scaled m k (constant c) = refl
  scaled m k (slope c) = cong (c ·_) (sym (product m k)) ∙ ·Assoc c (pos (suc m)) (pos (suc k))

  positive : ∀ g (B : Bound (P.table g)) m k → cut B ≤ k →
    P.eval g (pos (suc m) · pos (suc k)) ≡ apply (stretch m (tail B)) k
  positive g B m k large = cong (P.eval g) (product m k)
    ∙ agrees B (index m k) (≤-trans large ≤SumLeft)
    ∙ scaled m k (tail B)

  negative : ∀ g (B : Bound (P.table g)) m k → cut B ≤ k →
    P.eval g (negsuc m · pos (suc k)) ≡ apply (neg (stretch m (tail B))) k
  negative g B m k large = cong (P.eval g) (negsuc·pos m (suc k))
    ∙ P.odd g (pos (suc m) · pos (suc k))
    ∙ cong -_ (positive g B m k large)
    ∙ negate (stretch m (tail B)) k

  skip : ∀ m f g k → m ≤ k → P.table (P.at m f g) k ≡ P.table g k
  skip m f g k beyond with discreteℕ m (suc k)
  ... | yes e = Empty.rec (¬m<m {m = k} (subst (_≤ k) e beyond))
  ... | no _ = refl

  after : ∀ f g → Bound (P.table f) → Bound (P.table g) → Bound (P.table (P.compose f g))
  after f g (eventual n (constant c) ok) B =
    eventual n (constant (P.eval g c)) (λ k large → cong (P.eval g) (ok k large))
  after f g (eventual n (slope (pos zero)) ok) B =
    eventual n (constant (P.eval g (pos zero))) (λ k large → cong (P.eval g) (ok k large))
  after f g (eventual n (slope (pos (suc m))) ok) B =
    eventual (n + cut B) (stretch m (tail B)) (λ k large →
      cong (P.eval g) (ok k (≤-trans ≤SumLeft large))
      ∙ positive g B m k (≤-trans ≤SumRight large))
  after f g (eventual n (slope (negsuc m)) ok) B =
    eventual (n + cut B) (neg (stretch m (tail B))) (λ k large →
      cong (P.eval g) (ok k (≤-trans ≤SumLeft large))
      ∙ negative g B m k (≤-trans ≤SumRight large))

bound : (p : P.Program) → Bound (P.table p)
bound (P.linear f) = eventual 0 (slope (U.score f)) (λ _ _ → refl)
bound (P.set c) = eventual 0 (constant c) (λ _ _ → refl)
bound (P.at m f g) = eventual (m + cut B) (tail B) λ k large →
  skip m f g k (≤-trans ≤SumLeft large) ∙ agrees B k (≤-trans ≤SumRight large)
  where B = bound g
bound (P.compose f g) = after f g (bound f) (bound g)
