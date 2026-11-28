{-# OPTIONS --cubical --safe --guardedness #-}
module PureForwardSteps where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Data.Bool.Base using (Bool; true; false)
import DependentSyntax

module Forward {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) where
  open DependentSyntax.Language X F
  private variable G : Type ℓ

  -- Only the printed computation directions, under the reindexing contexts
  -- admitted by Conv. Reflexivity, inverse and composition belong to the
  -- equational closure and therefore do not count as primitive steps.
  Truth : ConvTree.Motive ℓ-zero
  Truth _ = Bool
  predicate : ConvTree.Algebra Truth
  ConvTree.Algebra.unit-case predicate x = false
  ConvTree.Algebra.inv-case predicate e f = false
  ConvTree.Algebra.seq-case predicate e f x y = false
  ConvTree.Algebra.sub-case predicate σ e p = p
  ConvTree.Algebra.primitive-case predicate r = true

  forward : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v}
            → Conv G a b → Bool
  forward = ConvTree.fold predicate

  data Steps {G : Type ℓ} {A : Fam G} :
             {u v : Section A} → Tm G A u → Tm G A v → Type (ℓ-suc ℓ) where
    done : {u : Section A} {a : Tm G A u} → Steps a a
    step : {u v w : Section A} {a : Tm G A u} {b : Tm G A v} {c : Tm G A w} →
           (e : Conv G a b) → forward e ≡ true → Steps b c → Steps a c
