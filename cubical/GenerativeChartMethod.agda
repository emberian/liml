{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeChartMethod where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import GenerativeChartExtension as G
import GenerativeObservationDispatch

-- Each named query is supplied on all old labels and all fresh labels.
-- An archived method keeps its original specification. A receiver at a
-- widened fiber must also present the actual agreement of a new chart
-- with the prior chart, as part of the read permit it returns.
module Split {ℓ} (Addr : Type) (A B C D : Type ℓ) (old : A ≃ B)
    (prior : Addr → B → Bool) (added : Addr → D → Bool) where
  Stage = Lift {j = ℓ} Bool
  original after : Stage
  original = lift false
  after = lift true

  Input : Stage → Type ℓ
  Input (lift false) = A
  Input (lift true) = A ⊎ C

  module M = GenerativeObservationDispatch.Model Addr Stage (Unit* {ℓ}) (λ k _ → Input k)

  query : Addr → B ⊎ D → Bool
  query a (inl l) = prior a l
  query a (inr l) = added a l

  table : M.Installation
  M.Installation.CanRead table _ _ (lift false) _ _ = Unit*
  M.Installation.CanRead table _ _ (lift true) _ _ = G.Extension old C D
  M.Installation.observe table _ a (lift false) _ x _ = prior a (old .fst x)
  M.Installation.observe table _ a (lift true) _ x w = query a (w .fst .fst x)

  -- The shape of a live authorization is independent of which branch
  -- later consumes the Boolean answer. It constructs a complete numbered
  -- chart over the grown fiber from precisely its missing part.
  repair : (c : Stage) (a : Addr) (x : Input after) →
    M.Installation.CanRead table c a after tt* x ≃ (C ≃ D)
  repair _ _ _ = G.exact old

  old-result : (c : Stage) (a : Addr) (x : A) (e : G.Extension old C D) →
    M.Installation.observe table c a after tt* (inl x) e ≡
    M.Installation.observe table c a original tt* x tt*
  old-result c a x e = cong (query a) (e .snd x)

  fresh-result : (c : Stage) (a : Addr) (x : C) (e : G.Extension old C D) →
    M.Installation.observe table c a after tt* (inr x) e ≡ added a (G.recover old e .fst x)
  fresh-result c a x e = cong (query a) (G.fresh-address old e x)
