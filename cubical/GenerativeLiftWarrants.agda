{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeLiftWarrants where

open import Cubical.Foundations.Prelude
import GenerativeRenBinder
import GenerativeSubBinderWarrants

-- Both typed map actions extend the same warrant environment under a binder.
module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  open GenerativeRenBinder.Model K T Answers public
  open GenerativeSubBinderWarrants.Model K T Answers public
    using (module SubBinder; lift-sub-paid; under-sub-paid)
