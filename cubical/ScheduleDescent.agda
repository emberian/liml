{-# OPTIONS --cubical --safe --guardedness #-}
module ScheduleDescent where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Bool.Base using (Bool; false)
open import Cubical.Data.Bool.Properties using (isSetBool)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.List.Base using (List)
import Cubical.HITs.PropositionalTruncation as PT
import ClockWords

module At {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  module C = ClockWords.At X F gate
  module In {G : Type ℓ} (Γ : C.P.M.Con G) (x : G → X) (A : X → Type ℓ) where
    open C.P.Scope Γ x A
    open C.In Γ x A

    module Between (a b : Raw) where
      Paths = node a ≡ node b

      -- A live screenshot can keep a concrete schedule and the evidence
      -- that the schedule realizes its current conversion.
      Certificate : Paths → Type (ℓ-suc ℓ)
      Certificate p = Σ[ w ∈ Word a b ] route w ≡ p

      carry : ∀ {p q} → p ≡ q → Certificate p → Certificate q
      carry h (w , e) = w , e ∙ h

      carry-lift : ∀ {p q} (h : p ≡ q) (d : Certificate p)
        → PathP (λ i → Certificate (h i)) d (carry h d)
      carry-lift h (w , e) i = w , compPath-filler e h i

      carry-keeps-log : ∀ {p q} (h : p ≡ q) (d : Certificate p) (axis : Bool)
        → trace (fst (carry h d)) axis ≡ trace (fst d) axis
      carry-keeps-log h d axis = refl

      -- Forgetting the chosen schedule yields the image inside the actual
      -- path space. Raw indices may themselves carry paths, so this domain
      -- records mere realizability, without pretending to cover all Paths.
      Represented = Σ[ p ∈ Paths ] PT.∥ Certificate p ∥₁

      realized : Word a b → Represented
      realized w = route w , PT.∣ w , refl ∣₁

      equal-realizations : ∀ {u v} → route u ≡ route v → realized u ≡ realized v
      equal-realizations = Σ≡Prop (λ _ → PT.squash₁)

      module Observer {u : Level} {Result : Type u} (read : Word a b → Result) where
        Admissible = (w v : Word a b) → route w ≡ route v → read w ≡ read v

        Factorization = Σ[ f ∈ (Represented → Result) ] ((w : Word a b) → f (realized w) ≡ read w)

        necessary : Factorization → Admissible
        necessary (f , compute) w v h =
          sym (compute w) ∙ cong f (equal-realizations h) ∙ compute v

        module ForSet (is-set : isSet Result) (respects : Admissible) where
          descend : Represented → Result
          descend (p , support) = PT.rec→Set is-set
            (λ d → read (fst d))
            (λ d d' → respects (fst d) (fst d') (snd d ∙ sym (snd d'))) support

          computes : (w : Word a b) → descend (realized w) ≡ read w
          computes w = refl

          unique : (factor : Factorization) → descend ≡ fst factor
          unique (f , compute) = funExt λ where
            (p , support) → PT.elim {P = λ s → descend (p , s) ≡ f (p , s)}
              (λ _ → is-set _ _) (λ where
                (w , e) → sym (compute w) ∙ cong f (Σ≡Prop (λ _ → PT.squash₁) e)) support

          unique-factorization : isContr Factorization
          unique-factorization = (descend , computes) , λ factor →
            Σ≡Prop (λ _ → isPropΠ λ _ → is-set _ _) (unique factor)

      module WatchedPort (axis initial : Bool) where
        module Read = Observer (λ w → wire-port initial (trace w axis))

        actual : Read.Factorization
        actual = (λ z → observe (fst z) axis initial) , (λ w → wire-port-correct w axis initial)

        -- Cubical transport is the unique path-invariant extension of the
        -- concrete wire observer, at every represented conversion.
        transport-is-unique : isContr Read.Factorization
        transport-is-unique = Read.ForSet.unique-factorization isSetBool (Read.necessary actual)

    module ExchangeWitness {g a a' b b'} (c : Guard g) (s : Step a a') (t : Step b b') where
      open Exchange c s t
      open Between (branch c a b) (branch c a' b')

      -- Both archives can name literally the same certified conversion.
      -- Their stored execution schedules remain observably distinct.
      left-first right-first : Certificate (route lr)
      left-first = lr , refl
      right-first = rl , sym same-route

      different-archives : left-first ≡ right-first → ⊥
      different-archives eq = different-histories (cong (λ d → trace (fst d) false) eq)

      module Exact = Observer (λ w → trace w false)

      exact-log-cannot-descend : Exact.Factorization → ⊥
      exact-log-cannot-descend f = different-histories (Exact.necessary f lr rl same-route)

      exact-log-cannot-read-path : (read-path : Paths → List Bool)
        → ((w : Word (branch c a b) (branch c a' b')) → read-path (route w) ≡ trace w false) → ⊥
      exact-log-cannot-read-path f computes = exact-log-cannot-descend ((λ z → f (fst z)) , computes)
