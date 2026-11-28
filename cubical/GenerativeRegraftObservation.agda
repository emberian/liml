{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRegraftObservation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq; retEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Empty.Base using (⊥*)
import GenerativeRegraftUniversality
import ResidentProtocol as RP

-- A result varies with the cut reached by the eastern vat. Starting at
-- x, a coherent rule for *all* regrafts into that moving cut is exactly
-- a seed at x. The action on a particular regraft is exhibited below.
module Actions {ℓ} (X : Type ℓ) (Merge : X → X → Type ℓ)
  (route : (x y : X) → Merge x y ≃ (x ≡ y)) (x : X) where
  module Results {r} (R : X → Type r) where
    Observer = (y : X) → Merge x y → R y
    seed : Observer → R x
    seed f = f x (invEq (route x x) refl)

    follow : R x → Observer
    follow u y m = subst R (fst (route x y) m) u

    action : (f : Observer) (y : X) (m : Merge x y) → follow (seed f) y m ≡ f y m
    action f y m = J (λ z p → subst R p (seed f) ≡ f z (invEq (route x z) p))
      (substRefl {B = R} (seed f)) (fst (route x y) m) ∙ cong (f y) (retEq (route x y) m)

    classify : Observer ≃ R x
    classify = isoToEquiv (iso seed follow
      (λ u → cong (λ p → subst R p u) (secEq (route x x) refl) ∙ substRefl {B = R} u)
      (λ f → funExt λ y → funExt (action f y)))

  -- A plain result type has trivial transport, even for nontrivial
  -- routes in X. This applies to observations natural in the new cut.
  constant : ∀ {r} {Z : Type r} (f : (y : X) → Merge x y → Z)
    {y z} (m : Merge x y) (n : Merge x z) → f y m ≡ f z n
  constant {Z = Z} f {y} {z} m n = sym (Flat.action f y m) ∙ Flat.action f z n
    where module Flat = Results (λ _ → Z)

  data State : Type ℓ where
    parked : X → State
    joined : (y : X) → Merge x y → State

  signature : RP.Signature ℓ ℓ ℓ
  signature .RP.Signature.World = State
  signature .RP.Signature.Command (parked _) = Unit*
  signature .RP.Signature.Command (joined _ _) = ⊥*
  signature .RP.Signature.Answer (parked y) _ = x ≡ y
  signature .RP.Signature.Answer (joined _ _) ()
  signature .RP.Signature.next (parked y) _ p = joined y (invEq (route x y) p)
  signature .RP.Signature.next (joined _ _) ()

  module P = RP.Protocol signature using (Program; Play; ret; call; end; value)

  module Resident {r} (R : X → Type r) (u : R x) where
    Result : State → Type r
    Result (parked y) = R y
    Result (joined y _) = R y

    resume : (y : X) → P.Program Result (parked y)
    resume y = P.call tt* λ p → P.ret (Results.follow R u y (invEq (route x y) p))

    arrived : (y : X) (p : x ≡ y) →
      P.end (resume y) (p , tt*) ≡ joined y (invEq (route x y) p)
    arrived _ _ = refl

    returns : (y : X) (p : x ≡ y) → P.value (resume y) (p , tt*) ≡ subst R p u
    returns y p = cong (λ q → subst R q u) (secEq (route x y) p)

module Captures {ℓ} (X : Type ℓ) (x : X) where
  open GenerativeRegraftUniversality.Family X using (Merges; represents)
  open Actions X Merges represents x public
