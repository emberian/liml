{-# OPTIONS --cubical --safe --guardedness #-}
module ChartProofTailData where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (ℤ; pos; _·_)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_)

-- A table at index k describes the result on positive winding k+1.
data Tail : Type where
  constant slope : ℤ → Tail

apply : Tail → ℕ → ℤ
apply (constant z) k = z
apply (slope c) k = c · pos (suc k)

record Bound (t : ℕ → ℤ) : Type where
  constructor eventual
  field
    cut : ℕ
    tail : Tail
    agrees : (k : ℕ) → cut ≤ k → t k ≡ apply tail k
open Bound public
