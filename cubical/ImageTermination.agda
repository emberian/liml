{-# OPTIONS --cubical --safe --guardedness #-}
module ImageTermination where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; _<_; suc-≤-suc; ≤SumLeft; ≤SumRight;
  <-k+; <-+k; <-wellfounded; ≤-trans; zero-≤)
open import Cubical.Induction.WellFounded using (Acc; acc; WellFounded)
import PresentedImage

module At {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  module P = PresentedImage.At X F gate
  module In {G : Type ℓ} (Γ : P.M.Con G) (x : G → X) (A : X → Type ℓ) where
    open P.Scope Γ x A
    module M = P.M

    -- Count every branch site at which a presented reduction may occur.
    -- The generators treat a demand and its suspended continuation as a leaf.
    weight : Raw → ℕ
    weight (M.finish t) = zero
    weight (M.demand k u y body) = zero
    weight (M.choose c children) = suc (weight (children true) + weight (children false))

    decreases : ∀ {a b} → Step a b → weight b < weight a
    decreases (β-true a b) = suc-≤-suc (≤SumLeft {k = weight b})
    decreases (β-false a b) = suc-≤-suc (≤SumRight {k = weight a})
    decreases (left c s b) = suc-≤-suc (<-+k {k = weight b} (decreases s))
    decreases (right c a t) = suc-≤-suc (<-k+ {k = weight a} (decreases t))

    -- The predecessor of a body in the accessibility tree is its reduct.
    Reduct : Raw → Raw → Type (ℓ-suc ℓ)
    Reduct b a = Step a b

    descend : (a : Raw) → Acc _<_ (weight a) → Acc Reduct a
    descend a (acc next) = acc (λ b s → descend b (next (weight b) (decreases s)))

    strong-normalization : WellFounded Reduct
    strong-normalization a = descend a (<-wellfounded (weight a))

    -- The same measure is a uniform upper bound on every reduction schedule,
    -- including schedules that reduce branches about to be discarded.
    data Steps : ℕ → Raw → Raw → Type (ℓ-suc ℓ) where
      stop : ∀ {a} → Steps zero a a
      more : ∀ {n a b c} → Step a b → Steps n b c → Steps (suc n) a c

    length-bound : ∀ {n a b} → Steps n a b → n ≤ weight a
    length-bound stop = zero-≤
    length-bound (more s rest) = ≤-trans (suc-≤-suc (length-bound rest)) (decreases s)
