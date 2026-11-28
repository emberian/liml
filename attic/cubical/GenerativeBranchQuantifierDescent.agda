{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeBranchQuantifierDescent where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; _∙ₑ_; propBiimpl→Equiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Bool using (Bool; false; true; false≢true)
open import Cubical.Data.Empty using (⊥; isProp⊥; uninhabEquiv)
open import Cubical.Data.Unit.Base using (Unit; tt)
import Cubical.HITs.PropositionalTruncation as Trunc
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁; squash₁)
import GenerativeBranchMerge as C
open import GenerativeBranchPaidOutcomes as Outcome using (Paid; at; Profile; Screenshot; possible; necessary; second; returned; captured)
import TwoCaseDescent

module At (p : C.Point) (shape : Profile p) where
  open Profile shape
  private module D = TwoCaseDescent.Merge responses

  module Policy {v} (test : Paid → Type v) where
    -- Some uses mere existence; Every retains the dependent product of
    -- proof objects. Both range over the very same actual future plays.
    module Some = D.Entries (λ x → possible test (at p x)) using (module Hole; Extensions; repayments)
    module Every = D.Entries (λ x → necessary test (at p x)) using (module Hole; Extensions; repayments)
    may-due : Some.Hole.Runs ≃ (possible test second ≃ possible test returned)
    may-due = Some.repayments ∙ₑ pathToEquiv
      (λ i → possible test (continuing i) ≃ possible test (ended i))
    must-due : Every.Hole.Runs ≃ (necessary test second ≃ necessary test returned)
    must-due = Every.repayments ∙ₑ pathToEquiv
      (λ i → necessary test (continuing i) ≃ necessary test (ended i))

  -- The direct address is accepted. At the second-request address the
  -- actual final warrant must be true. Only the delayed branch can pay
  -- either true or false, according to its independent further reply.
  positive : Paid → Type
  positive (false , _ , b) = b ≡ true
  positive (true , _ , _) = Unit
  private module Check = Policy positive

  some-passes : Check.Some.Hole.Runs
  some-passes = invEq Check.may-due (propBiimpl→Equiv squash₁ squash₁
    (λ _ → ∣ tt , tt ∣₁) (λ _ → ∣ true , refl ∣₁))

  every-fails : Check.Every.Hole.Runs → ⊥
  every-fails attempt = false≢true (invEq (fst Check.must-due attempt) (λ _ → tt) false)

  some-installs : Check.Some.Extensions
  some-installs = Check.Some.Hole.Ask.VM.value Check.Some.Hole.Ask.resident some-passes

  -- Changing just the policy at the direct address reverses the result.
  -- Both branches can now violate the policy, while the delayed branch
  -- alone can satisfy it. The universal claim descends as an empty fiber.
  delayed-positive : Paid → Type
  delayed-positive (false , _ , b) = b ≡ true
  delayed-positive (true , _ , _) = ⊥
  private module Delayed = Policy delayed-positive

  every-agrees : Delayed.Every.Hole.Runs
  every-agrees = invEq Delayed.must-due (uninhabEquiv (λ all → false≢true (all false)) (λ all → all tt))

  some-fails : Delayed.Some.Hole.Runs → ⊥
  some-fails attempt = Trunc.rec isProp⊥ snd (fst (fst Delayed.may-due attempt) ∣ true , refl ∣₁)

  every-installs : Delayed.Every.Extensions
  every-installs = Delayed.Every.Hole.Ask.VM.value Delayed.Every.Hole.Ask.resident every-agrees

module Source = At C.start captured

module Along {p : C.Point} (route : C.start ≡ p) = At p (subst Profile route captured)

-- Apply this interface directly to Outcome.Recheck.image receipt or
-- Outcome.Away.image clock, keeping the outcome map of that actual cut.
module Screen (image : Screenshot) = At (fst image) (snd image)
