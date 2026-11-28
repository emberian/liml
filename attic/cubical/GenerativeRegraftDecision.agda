{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRegraftDecision where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Relation.Nullary using (Dec; Discrete→isSet; EquivPresDec)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc)
open import Cubical.Data.Int.Properties using (posNotnegsuc)
open import Cubical.HITs.S1.Base using (S¹; base; ΩS¹≡ℤ)
open import GenerativeRegraftUniversality using (module Family)

module Circle where
  open Family S¹ using (Merges; represents)

  windings : Merges base base ≃ ℤ
  windings = represents base base ∙ₑ pathToEquiv ΩS¹≡ℤ

  -- A total witness-producing admission procedure for all arrivals at
  -- even this fixed signature would decide equality on the circle.
  -- By Hedberg its identity types would be propositions; the loop
  -- space at base has the distinct integers 0 and -1.
  no-decider : ((x y : S¹) → Dec (Merges x y)) → ⊥
  no-decider choose = posNotnegsuc 0 0 (propℤ (pos 0) (negsuc 0))
    where
    set-circle = Discrete→isSet (λ x y → EquivPresDec (represents x y) (choose x y))
    propℤ = subst isProp ΩS¹≡ℤ (set-circle base base)
