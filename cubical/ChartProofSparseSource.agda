{-# OPTIONS --cubical --safe --guardedness #-}
module ChartProofSparseSource where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Int.Base using (ℤ)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Nat.Properties using (discreteℕ; injSuc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary.Base using (yes; no)
import Cubical.Data.Empty as Empty
import CircleChartPolicy as C
import ChartProofTransformer as P
import ChartProofMaterialization as M
import ChartProofEventTable as V
import ChartProofSparse as S
open import ChartProofTailData using (Tail)

-- Each saved row becomes one exact-magnitude branch. Receivers can
-- rehydrate any finite dictionary, including ones with repeated keys.
private
  chain : Tail → List (ℕ × ℤ) → P.Program
  chain d [] = M.emit d
  chain d ((j , z) ∷ rs) = P.at (suc j) (P.set z) (chain d rs)

  row-count : ∀ d rs k → P.table (chain d rs) k ≡ V.lookup (V.entries d rs) k
  row-count d [] k = M.emit-law d k
  row-count d ((j , z) ∷ rs) k with discreteℕ (suc j) (suc k) | discreteℕ j k
  ... | yes _ | yes _ = refl
  ... | yes p | no miss = Empty.rec (miss (injSuc p))
  ... | no miss | yes p = Empty.rec (miss (cong suc p))
  ... | no _ | no _ = row-count d rs k

open-table : V.Table → P.Program
open-table z = chain (V.default z) (V.rows z)

install : (z : V.Table) → P.policy (open-table z) ≡ V.policy z
install (V.entries d rs) = sym (P.presentation (chain d rs)) ∙ cong (invEq C.tables) (funExt (row-count d rs))

normalize : P.Program → P.Program
normalize p = open-table (S.save p)

preserves : (p : P.Program) → P.policy (normalize p) ≡ P.policy p
preserves p = install (S.save p) ∙ S.install p
