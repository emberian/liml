{-# OPTIONS --cubical --safe --guardedness #-}
module ChartProofTailAction where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base as N using (ℕ; zero; suc; _+_)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; _·_; -_)
open import Cubical.Data.Int.Properties using (pos·pos; -DistL·; ·Assoc)
open import ChartProofTailData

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
