{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSequenceReadback where

open import Cubical.Foundations.Prelude
import GenerativeSequenceNormalization
import GenerativePaidConversion

-- The receiver need not receive any comparison axiom, authored warrant or
-- normalizer law. The comparison is built by the generative metatheory.
module Model {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module Law = GenerativePaidConversion.Model K T Answers using (agreement)
  module Installed = GenerativeSequenceNormalization.Model.Installed Addr K T Answers Law.agreement
    using (one; same)
