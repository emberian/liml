{-# OPTIONS --cubical --safe --guardedness #-}
module ChartProofSparseData where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (ℤ)
open import Cubical.Data.List.Base using (List)
open import Cubical.Data.Empty.Base using (⊥)
import ChartProofTransformer as P
open import ChartProofTailData using (Tail; apply)

-- Events are candidate exceptions. A program may compute its fallback
-- even at a listed event. Repeated event positions are harmless.
record Support (t : ℕ → ℤ) : Type where
  constructor supported
  field
    events : List ℕ
    fallback : Tail
    outside : (k : ℕ) → (P.member k events → ⊥) → t k ≡ apply fallback k
open Support public
