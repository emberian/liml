{-# OPTIONS --cubical --safe --guardedness #-}
module ChartProofSparse where

open import Cubical.Foundations.Prelude
import ChartProofTransformer as P
import ChartProofPreimage as I
import ChartProofSparseCompiler
import ChartProofEventTable as Table

private module S = ChartProofSparseCompiler.Compiler I.preimage (λ m j k → I.complete m j {k})

open S public using () renaming (compile to support)

-- A fully evaluated dictionary can be installed without the authoring
-- syntax. Each indexed row is an exact result of running that syntax.
save : P.Program → Table.Table
save p = Table.save (support p)

install : (p : P.Program) → Table.policy (save p) ≡ P.policy p
install p = Table.reinstall (P.policy p) (support p)
