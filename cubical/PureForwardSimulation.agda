{-# OPTIONS --cubical --safe --guardedness #-}
module PureForwardSimulation where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Data.Bool.Base using (true)
open import Cubical.Data.Bool.Properties using (false≢true)
import Cubical.Data.Empty.Base as Empty
open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
open import Cubical.Data.Nat.Order using (_<_; _≤_; zero-≤; suc-≤-suc; ≤-trans; <-wellfounded)
open import Cubical.Induction.WellFounded using (Acc; acc)
import DependentSyntax
import PureForwardSteps
import PureGeneratedSteps
import PureSourceErasure
import PureWeakNormalization as W

module At {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) where
  open DependentSyntax.Language X F
  module S = PureGeneratedSteps.At X F
  module O = PureForwardSteps.Forward X F
  open PureSourceErasure.At X F using (erase)
  open O using (forward)
  private variable
    G : Type ℓ
    A : Fam G
    u v : Section A
    a : Tm G A u
    b : Tm G A v

  -- Interpret the source primitive into an arbitrary model of its rules.
  -- The primitive is nonrecursive. Reindexing is handled by the free fold.
  interpret-rule : ∀ {j} (R : S.Rel j) → S.Laws R → PrimitiveRule G a b → R G a b
  interpret-rule R laws (rule-betaTrue m t f) = S.Laws.law-betaTrue laws m t f
  interpret-rule R laws (rule-betaFalse m t f) = S.Laws.law-betaFalse laws m t f
  interpret-rule R laws (rule-betaPi aT b x) = S.Laws.law-betaPi laws aT b x
  interpret-rule R laws (rule-betaFst bT a b) = S.Laws.law-betaFst laws bT a b
  interpret-rule R laws (rule-betaSnd bT a b) = S.Laws.law-betaSnd laws bT a b
  interpret-rule R laws (rule-betaBox Γ b σ) = S.Laws.law-betaBox laws Γ b σ
  interpret-rule R laws (rule-betaCoe B x v) = S.Laws.law-betaCoe laws B x v
  interpret-rule R laws (rule-instId t) = S.Laws.law-instId laws t
  interpret-rule R laws (rule-instComp t ρ σ) = S.Laws.law-instComp laws t ρ σ
  interpret-rule R laws (rule-instTop {A = A} σ a) = S.Laws.law-instTop laws {A = A} σ a
  interpret-rule R laws (rule-instLam A b σ) = S.Laws.law-instLam laws A b σ

  Reading : ConvTree.Motive (ℓ-suc (ℓ-suc ℓ))
  Reading {i = G , A} {x = u , a} {y = v , b} e = forward e ≡ true → S.Generated G a b

  machine : ConvTree.Algebra Reading
  ConvTree.Algebra.unit-case machine _ h = Empty.rec (false≢true h)
  ConvTree.Algebra.inv-case machine _ _ h = Empty.rec (false≢true h)
  ConvTree.Algebra.seq-case machine _ _ _ _ h = Empty.rec (false≢true h)
  ConvTree.Algebra.primitive-case machine r h R laws = interpret-rule R laws r
  ConvTree.Algebra.sub-case machine (_ , _ , σ) e ih h R laws =
    S.Laws.law-reindex laws σ (ih h R laws)

  as-generated : (e : Conv G a b) → forward e ≡ true → S.Generated G a b
  as-generated = ConvTree.fold machine

  forward-step : (e : Conv G a b) → forward e ≡ true → erase a W.↝ erase b
  forward-step e h = S.simulate (as-generated e h)

  bound : Tm G A u → ℕ
  bound t = W.weight (erase t)

  decreases : (e : Conv G a b) → forward e ≡ true → bound b < bound a
  decreases {a = a} {b = b} e h = W.decreases {erase a} {erase b} (forward-step e h)

  Forward : S.Typed G A → S.Typed G A → Type (ℓ-suc ℓ)
  Forward (v , b) (u , a) = Σ[ e ∈ Conv _ a b ] (forward e ≡ true)

  all-source-reductions-terminate : (t : S.Typed G A) → Acc Forward t
  all-source-reductions-terminate {G = G} {A = A} t = go t (<-wellfounded (bound (snd t)))
    where
    go : (t : S.Typed G A) → Acc _<_ (bound (snd t)) → Acc Forward t
    go (u , a) (acc rec) = acc (λ { (v , b) (e , h) → go (v , b) (rec (bound b) (decreases e h)) })

  read-trace : O.Steps a b → S.Steps a b
  read-trace O.done = S.done
  read-trace (O.step e h rest) = S.step (as-generated e h) (read-trace rest)

  length : O.Steps a b → ℕ
  length O.done = zero
  length (O.step _ _ rest) = suc (length rest)

  source-step-bound : (p : O.Steps a b) → length p ≤ bound a
  source-step-bound O.done = zero-≤
  source-step-bound (O.step e h rest) = ≤-trans (suc-≤-suc (source-step-bound rest)) (decreases e h)
