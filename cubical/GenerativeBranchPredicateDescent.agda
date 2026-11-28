{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeBranchPredicateDescent where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; invEquiv; retEq; _∙ₑ_; propBiimpl→Equiv)
open import Cubical.Data.Bool using (false; true; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (tt)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)
import GenerativeBranchMerge as C
import TwoCaseDescent

-- The very same proposed merger has different answers for different
-- observations of the original resident. A chosen observation can
-- descend even when extending the whole open program is impossible.
module At (p : C.Point) (shape : C.At.Shape p) where
  private module Before = C.At p using (Input; Plays)
  module Cut = C.At.Merge p shape using (old)
  module Chart = TwoCaseDescent.Merge Cut.old
  open Before using (Input; Plays)

  -- Applies to arbitrary proof fibers and the paths of their stored
  -- proof objects, including observations authored against this cut.
  module Predicate {v} (P : Input → Type v) = Chart.Entries P
  module Paid {v} (P : Input → Type v) (w : ∀ x → P x) = Chart.Evidence P w

  all-plays-fail : Predicate.Extensions Plays → ⊥
  all-plays-fail ext = false≢true (sym (retEq collapse false) ∙
    cong (invEq collapse) (λ _ → tt) ∙ retEq collapse true)
    where
    seam = fst (Predicate.witnesses Plays) ext
    collapse = invEquiv (shape .snd .snd .fst) ∙ₑ seam ∙ₑ shape .snd .snd .snd

  Possible : Input → Type
  Possible x = ∥ Plays x ∥₁

  -- The assertion that some completion is possible has a common
  -- interpretation on the merged case, even with the full old table fixed.
  possibility-survives : Predicate.Extensions Possible
  possibility-survives = invEq (Predicate.witnesses Possible)
    (propBiimpl→Equiv squash₁ squash₁
      (λ _ → ∣ invEq (shape .snd .snd .snd) tt ∣₁)
      (λ _ → ∣ invEq (shape .snd .snd .fst) false ∣₁))

module Captured = At C.start C.source-shape
module After {y} (clock : C.Code.address C.origin i1 ≡ y) where
  private module M = C.Away clock
  open At M.arrived M.shape public
