{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSubscopeExecution where

open import Cubical.Foundations.Prelude hiding (Sub)
import DependentInterface
import GenerativeAnnotatedScope as C
import GenerativeSupportMask as M
import GenerativeSupportOverlap as Meet
import GenerativeSubscopeChart as Charts
import GenerativeSubscopeChain
open import GenerativeSupportClosure using (Closed)

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module I = DependentInterface.Model K T using (compose)
  private module P = GenerativeSubscopeChain.Model K T Answers using (module At)

  module At {Γ} (s : C.ScopeCode Γ) where
    open P.At s public using (Cut; module Move; identity; module Chain)

    module Diamond (m n : M.Mask Γ) (h : Closed s m) (k : Closed s n)
      (hm : Closed s (Meet.meet m n)) (hu : Closed s (M.join m n)) where
      private
        inside = Meet.meet m n
        outside = M.join m n
        west = Charts.meet-left m n
        east = Charts.meet-right m n
        w = M.left m n
        e = M.right m n
        long = M.trans inside m outside west w

      abstract
        commute : I.compose (Move.project inside m west hm h) (Move.project m outside w h hu)
          ≡ I.compose (Move.project inside n east hm k) (Move.project n outside e k hu)
        commute = sym (Chain.fusion inside m outside west w long hm h hu)
          ∙ Chain.fusion inside n outside east e long hm k hu
