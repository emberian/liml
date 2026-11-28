{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSubscopeWords where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaSyntax as L
import GenerativeAnnotationTraversal as Tr
import GenerativeSupportMask as M
import GenerativeSubscopeChart as Chart

module At {Γ : L.Ctx} where
  written : (m n : M.Mask Γ) → m M.⊆ n → L.Sub (M.select m) (M.select n)
  written m n p = Tr.asSub (Chart.embed m n p)

  identity : (m : M.Mask Γ) → Path (L.Sub (M.select m) (M.select m)) (written m m (M.reflM m)) L.idS
  identity m i v = L.var (M.injective m (Chart.embed m m (M.reflM m) v) v (Chart.retains m m (M.reflM m) v) i)

  chain : (m n t : M.Mask Γ) (p : m M.⊆ n) (q : n M.⊆ t) (r : m M.⊆ t) →
    Path (L.Sub (M.select m) (M.select t)) (written m t r) (λ v → L.substT (written n t q) (written m n p v))
  chain m n t p q r i v = L.var (Chart.compose m n t p q r (~ i) v)
