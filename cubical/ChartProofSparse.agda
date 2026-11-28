{-# OPTIONS --cubical --safe --guardedness #-}
module ChartProofSparse where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (length)
open import Cubical.Data.List.Properties using (length-map)
open import Cubical.Data.Nat.Order using (_≤_)
import ChartProofSparseData as D
import ChartProofTransformer as P
import ChartProofPreimage as I
import ChartProofSparseCompiler
import ChartProofEventTable as Table

private module S = ChartProofSparseCompiler.Compiler I.preimage (λ m j k → I.complete m j {k})

open S public using () renaming (compile to support)
open ChartProofSparseCompiler public using (guard-bound)

-- A fully evaluated dictionary can be installed without the authoring
-- syntax. Each indexed row is an exact result of running that syntax.
save : P.Program → Table.Table
save p = Table.save (support p)

install : (p : P.Program) → Table.policy (save p) ≡ P.policy p
install p = Table.reinstall (P.policy p) (support p)

-- Even a very large literal guard contributes at most one stored row.
-- This counts rows and calls to the original table, independently of
-- the cost of arithmetic on each winding coordinate.
rows-bound : (p : P.Program) → length (Table.rows (save p)) ≤ guard-bound p
rows-bound p = subst (_≤ guard-bound p)
  (sym (length-map (λ j → j , P.table p j) (D.events (support p)))) (S.size p)
