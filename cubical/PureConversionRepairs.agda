{-# OPTIONS --cubical --safe --guardedness #-}
module PureConversionRepairs where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
import DependentSyntax
import RequestConversion

-- Additional reduction directions justified entirely in the old equational
-- calculus. The accompanying 2-cells describe their exact path semantics.
module Repairs {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) where
  open DependentSyntax.Language X F
  private variable D G : Type ℓ

  -- Reindexing the identity contraction competes with flattening its two
  -- instantiations. This orientation is already justified in the old Conv.
  contract-left-unit : {A : Fam D} {u : Section A} {s : G → D}
                       (t : Tm D A u) (σ : Sub G D s) →
                       Conv G (inst t (after ident σ)) (inst t σ)
  contract-left-unit t σ =
    through (inverse (instComp t ident σ)) (reindexConv σ (instId t))

  unit-sound : {A : Fam D} {u : Section A} {s : G → D}
               (t : Tm D A u) (σ : Sub G D s) (g : G) →
               sound (contract-left-unit t σ) g ≡ refl
  unit-sound t σ g = sym (lUnit refl)

  -- There is an independent overlap at binders even when the only
  -- substitution is identity. The old rules do not reduce under lambda.
  contract-lam-unit : {A : Fam G} {B : Fam (Σ G A)} {v : Section B}
    (aT : Ty G A) (b : Tm (Σ G A) B v) →
    Conv G (lam (tyInst aT ident) (inst b (liftSub {A = A} ident))) (lam aT b)
  contract-lam-unit aT b = through (inverse (instLam aT b ident)) (instId (lam aT b))

  lam-unit-sound : {A : Fam G} {B : Fam (Σ G A)} {v : Section B}
                   (aT : Ty G A) (b : Tm (Σ G A) B v) (g : G) →
                   sound (contract-lam-unit aT b) g ≡ refl
  lam-unit-sound aT b g = sym (lUnit refl)

  -- Lookup driven through a composed environment. Its result is the actual
  -- argument of the cons, reindexed in the downstream context.
  lookup-after : {C : Type ℓ} {A : Fam C} {r : D → C} {s : G → D}
    {u : (d : D) → A (r d)} (δ : Sub D C r) (a : Tm D (λ d → A (r d)) u)
    (σ : Sub G D s) →
    Conv G (inst (top {A = A}) (after (cons δ a) σ)) (inst a σ)
  lookup-after {A = A} δ a σ =
    through (inverse (instComp (top {A = A}) (cons δ a) σ))
            (reindexConv σ (instTop δ a))

  lookup-after-sound : {C : Type ℓ} {A : Fam C} {r : D → C} {s : G → D}
    {u : (d : D) → A (r d)} (δ : Sub D C r) (a : Tm D (λ d → A (r d)) u)
    (σ : Sub G D s) (g : G) → sound (lookup-after {A = A} δ a σ) g ≡ refl
  lookup-after-sound δ a σ g = sym (lUnit refl)

  -- The same two substitutions can elaborate a *dependent* lambda one at
  -- a time or in one pass. Its domain and body must change together.
  lam-after : {C : Type ℓ} {A : Fam C} {B : Fam (Σ C A)} {v : Section B}
    {r : D → C} {s : G → D} (aT : Ty C A) (b : Tm (Σ C A) B v)
    (ρ : Sub D C r) (σ : Sub G D s) →
    Conv G
      (lam (tyInst (tyInst aT ρ) σ)
        (inst (inst b (liftSub {A = A} ρ)) (liftSub {A = λ d → A (r d)} σ)))
      (lam (tyInst aT (after ρ σ)) (inst b (liftSub {A = A} (after ρ σ))))
  lam-after {A = A} {r = r} aT b ρ σ = through (inverse twice) once
    where
    twice = through (reindexConv σ (instLam aT b ρ))
                    (instLam (tyInst aT ρ) (inst b (liftSub {A = A} ρ)) σ)
    once = through (instComp (lam aT b) ρ σ) (instLam aT b (after ρ σ))

  lam-after-sound : {C : Type ℓ} {A : Fam C} {B : Fam (Σ C A)} {v : Section B}
    {r : D → C} {s : G → D} (aT : Ty C A) (b : Tm (Σ C A) B v)
    (ρ : Sub D C r) (σ : Sub G D s) (g : G) →
    sound (lam-after aT b ρ σ) g ≡ refl
  lam-after-sound aT b ρ σ g =
    cong₂ _∙_ (cong sym (sym (lUnit refl))) (sym (lUnit refl)) ∙ sym (lUnit refl)

  -- Administering a unit before an authored clock does not change what the
  -- whole demand carries, even when that clock is a nonconstant loop.
  module Packet (gate : X → X → X) where
    module Request = RequestConversion.At X F gate

    unit-then-clock : {q : D → X} {s : G → D} {y : X} {result : X → Type ℓ}
      (t : Tm D (λ _ → X) q) (σ : Sub G D s) (g : G) (cut : X)
      (clock : q (s g) ≡ y) (packet : Request.Payload cut result (q (s g))) →
      subst (Request.Payload cut result) (sound (contract-left-unit t σ) g ∙ clock) packet
        ≡ subst (Request.Payload cut result) clock packet
    unit-then-clock {result = result} t σ g cut clock packet =
      cong (λ path → subst (Request.Payload cut result) path packet)
        (cong (_∙ clock) (unit-sound t σ g) ∙ sym (lUnit clock))
