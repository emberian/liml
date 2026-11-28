{-# OPTIONS --cubical --safe --guardedness #-}
module GrantHistoryCoverage where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; fiber; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)
import Cubical.HITs.PropositionalTruncation as Tr
import CompleteHistoryCoverage

module Tails {o n b e} {Old : Type o} {New : Type n} {Seam : Type b}
    (left : Seam → Old) (right : Seam → New) (Tail : Pushout left right → Type e) where
  Grant = Pushout left right
  Complete = Σ Grant Tail

  carry : (Σ[ x ∈ Old ] Tail (inl x)) → Complete
  carry (x , t) = inl x , t

  module History = CompleteHistoryCoverage.Along carry

  GrantAncestry : Grant → Type _
  GrantAncestry g = Tr.∥ fiber inl g ∥₁

  -- A new grant matters precisely when some computation can finish
  -- after receiving it. Neither the old ancestor nor a completing
  -- future needs to be chosen to state this condition.
  Covered = (y : New) → Tr.∥ Tail (inr y) ∥₁ → GrantAncestry (inr y)

  private
    along : (x : Old) {g : Grant} (p : inl x ≡ g) (t : Tail g) → fiber carry (g , t)
    along x = J (λ g p → (t : Tail g) → fiber carry (g , t)) (λ t → (x , t) , refl)

    from-runs : History.Covers → Covered
    from-runs covers y = Tr.rec Tr.isPropPropTrunc (λ t →
      Tr.map (λ { ((x , h) , p) → x , cong fst p }) (covers (inr y , t)))

    to-runs : Covered → History.Covers
    to-runs covered (g , t) = all g t
      where
      local : (g : Grant) → Type _
      local g = (u : Tail g) → History.Ancestry (g , u)

      old : (x : Old) → local (inl x)
      old x u = Tr.∣ (x , u) , refl ∣₁
      fresh : (y : New) → local (inr y)
      fresh y u = Tr.map (λ { (x , p) → along x p u }) (covered y Tr.∣ u ∣₁)

      all : (g : Grant) → local g
      all (inl x) = old x
      all (inr y) = fresh y
      all (push s i) = isProp→PathP {B = λ j → local (push s j)}
        (λ j → isPropΠ (λ _ → Tr.isPropPropTrunc)) (old (left s)) (fresh (right s)) i

  complete-coverage : Covered ≃ History.Covers
  complete-coverage = propBiimpl→Equiv
    (isPropΠ λ _ → isPropΠ λ _ → Tr.isPropPropTrunc)
    (isPropΠ λ _ → Tr.isPropPropTrunc) to-runs from-runs

  -- Quantifies over all truth-valued predicates on complete interactions
  -- (including their history) at the indicated universe. Isolated fresh
  -- dead ends remain visible to prefix and liveness specifications.
  all-predicates : Covered ≃ History.Preserves _
  all-predicates = complete-coverage ∙ₑ History.universal
