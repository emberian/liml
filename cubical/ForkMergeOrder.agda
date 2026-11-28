{-# OPTIONS --cubical --safe --guardedness #-}
module ForkMergeOrder where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import ForkMerge

-- Vats may present the same two forks in opposite orders. Swapping them
-- reverses the comparison between vats and leaves the old-to-new axis of
-- each recorded square oriented in time.
module For {o n b l r : Level} {O : Type o} {N : Type n} {B : Type b}
           {L : Type l} {R : Type r} (old : B → O) (fresh : B → N) where
  module Shared = ForkMerge.Overlap old fresh

  module Order (left : Shared.Common → L) (right : Shared.Common → R) where
    module LR = Shared.Join left right
    module RL = Shared.Join right left

    reverse : RL.Space → LR.Space
    reverse (inl y) = inr y
    reverse (inr x) = inl x
    reverse (push s i) = push s (~ i)

    forward : LR.Space → RL.Space
    forward (inl x) = inr x
    forward (inr y) = inl y
    forward (push s i) = push s (~ i)

    private
      right-round : (x : RL.Space) → forward (reverse x) ≡ x
      right-round (inl y) = refl
      right-round (inr x) = refl
      right-round (push s i) = refl

      left-round : (x : LR.Space) → reverse (forward x) ≡ x
      left-round (inl x) = refl
      left-round (inr y) = refl
      left-round (push s i) = refl

    space-order : LR.Space ≃ RL.Space
    space-order = isoToEquiv (iso forward reverse right-round left-round)

    module Evidence {e : Level} (E : LR.Space → Type e) where
      module A = LR.Data E
      module Z = RL.Data (λ z → E (reverse z))

      flip-archive : A.Archive → Z.Archive
      flip-archive ((s , t) , kept) = (t , s) , (λ z i → kept z (~ i))

      unflip-archive : Z.Archive → A.Archive
      unflip-archive ((t , s) , kept) = (s , t) , (λ z i → kept z (~ i))

      archive-order : A.Archive ≃ Z.Archive
      archive-order = isoToEquiv (iso flip-archive unflip-archive (λ _ → refl) (λ _ → refl))

      flip-repair : (a : A.Archive) → A.Residual a → Z.Residual (flip-archive a)
      flip-repair a (new , rim) = (λ z j → new z (~ j)) , (λ b i j → rim b i (~ j))

      unflip-repair : (a : A.Archive) → Z.Residual (flip-archive a) → A.Residual a
      unflip-repair a (new , rim) = (λ z j → new z (~ j)) , (λ b i j → rim b i (~ j))

      repair-order : (a : A.Archive) → A.Residual a ≃ Z.Residual (flip-archive a)
      repair-order a = isoToEquiv (iso (flip-repair a) (unflip-repair a)
                                       (λ _ → refl) (λ _ → refl))

      merge-order : (a : A.Archive) (d : A.Residual a) (z : RL.Space)
        → Z.merge (flip-archive a) (flip-repair a d) z ≡ A.merge a d (reverse z)
      merge-order a d (inl y) = refl
      merge-order a d (inr x) = refl
      merge-order a d (push (inl z) j) = refl
      merge-order a d (push (inr z) j) = refl
      merge-order a d (push (push b i) j) = refl
