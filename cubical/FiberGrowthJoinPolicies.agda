{-# OPTIONS --cubical --safe --guardedness #-}
module FiberGrowthJoinPolicies where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; equivΠ; equivΠCod; _∙ₑ_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv; ua)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (Dec; Discrete)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import FiberGrowthJoin as J

module At {ℓ} (E : J.Joined → Type ℓ) where
  Input = (b : Bool) → E (inl b)
  X = E (inr tt)
  Repair : Input → Type ℓ
  Repair h = fiber (λ (w : (z : J.Joined) → E z) b → w (inl b)) h

  -- Histories can be recovered from their observables at the receiving
  -- cut because each actual seam has an inverse transport.
  private
    pair : (Bool → X) ≃ (X × X)
    pair = isoToEquiv (iso (λ f → f false , f true)
      (λ { (x , y) false → x ; (x , y) true → y })
      (λ _ → refl) (λ f → funExt (λ { false → refl ; true → refl })))

    arrivals : Input ≃ (X × X)
    arrivals = equivΠCod (λ b → pathToEquiv (λ i → E (push b i))) ∙ₑ pair

    curry : ∀ {ℓ'} (P : Type ℓ → Type ℓ') →
      ((p : X × X) → P (fst p ≡ snd p)) ≃ ((x y : X) → P (x ≡ y))
    curry P = isoToEquiv (iso (λ f x y → f (x , y)) (λ f p → f (fst p) (snd p)) (λ _ → refl) (λ _ → refl))

  -- Any uniform operation on all repair spaces is exactly the same
  -- information as that operation on all identity spaces of X.
  policies : ∀ {ℓ'} (P : Type ℓ → Type ℓ') →
    ((h : Input) → P (Repair h)) ≃ ((x y : X) → P (x ≡ y))
  policies P = equivΠ {B = λ h → P (Repair h)} {B' = λ p → P (fst p ≡ snd p)} arrivals
    (λ h → pathToEquiv (cong P (ua (J.At.common E h)))) ∙ₑ curry P

  unconditional : ((h : Input) → Repair h) ≃ isProp X
  unconditional = policies (λ Y → Y)

  decide : ((h : Input) → Dec (Repair h)) ≃ Discrete X
  decide = policies Dec

  unique : ((h : Input) → isProp (Repair h)) ≃ isSet X
  unique = policies isProp
