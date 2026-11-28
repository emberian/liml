{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionLambdaMetatheory where

open import Cubical.Foundations.Prelude hiding (Sub)
import ConversionLambda
import ConversionLambdaNormal
import ConversionLambdaSoundness
import ConversionLambdaEquations
import ConversionLambdaStability
import ConversionLambdaCertificates
import ConversionLambdaSubstitutions

-- Syntax, normalization and its laws for one typed family of primitives.
-- Portable source clients supply the ground sorts and the primitive codes.
module For {ℓ} (Base : Type ℓ) (Constant : ConversionLambda.Over.Sort Base → Type ℓ) where
  open ConversionLambdaNormal.For Base Constant public
  open ConversionLambdaSoundness.For Base Constant public using (normalizes; readback-complete)
  open ConversionLambdaEquations.For Base Constant public using (nf-invariant; path-equation; path-readback)
  open ConversionLambdaStability.For Base Constant public
    using (normal-stable; normalization-idempotent; module Across)
  open ConversionLambdaCertificates.For Base Constant public using (itinerary; itinerary-path; module Between)
  open ConversionLambdaSubstitutions.For Base Constant public
