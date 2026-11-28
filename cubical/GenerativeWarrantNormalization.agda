{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeWarrantNormalization where

open import Cubical.Foundations.Prelude
import GenerativeWarrantReadback
import GenerativeSemanticBeta
import GenerativePrincipalBeta
import GenerativeFunctionEta
import GenerativeSemanticEta

-- The directed source reducer runs at every arity and in every valid
-- telescope. Its term, warrant and proof-dependent continuation agree
-- with the independently normalized semantic interface at the same cut.
module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private
    module Read = GenerativeWarrantReadback.Model K T Answers using (Generators; module Verified)
    module App = GenerativeSemanticBeta.Model K T Answers using (beta)
    module Proj = GenerativePrincipalBeta.Model K T Answers using (first-beta; second-beta)
    module Lam = GenerativeFunctionEta.Model K T Answers using (function-eta)
    module Pair = GenerativeSemanticEta.Model K T Answers using (pair-eta)

  abstract
    laws : Read.Generators
    laws = record
      { beta = App.beta
      ; first-beta = Proj.first-beta
      ; second-beta = Proj.second-beta
      ; function-eta = Lam.function-eta
      ; pair-eta = Pair.pair-eta
      }

  open Read.Verified laws public using (forward; normalized-warrant; authored-normal)
