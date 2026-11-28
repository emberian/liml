{-# OPTIONS --cubical --safe --guardedness #-}
module ChartProofComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat.Base using (ℕ)
import CircleChartPolicy as Chart
import ChartProofTransformer as P
import ChartProofTails as B
import ChartTableComparison as C

search-limit : P.Program → P.Program → ℕ
search-limit p q = C.limit (B.bound p) (B.bound q)

-- The positive case compares the complete oriented editor, including
-- covariance under every pointed change of chart. The negative case
-- names the least positive winding at which its result differs.
compare : (p q : P.Program) →
  C.Check (P.table p) (P.table q) (search-limit p q) (P.policy p ≡ P.policy q)
compare p q = C.map-agreement restore (C.compare (B.bound p) (B.bound q))
  where
  restore : P.table p ≡ P.table q → P.policy p ≡ P.policy q
  restore h = sym (P.presentation p) ∙ cong (invEq Chart.tables) h ∙ P.presentation q
