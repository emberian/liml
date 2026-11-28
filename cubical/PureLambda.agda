{-# OPTIONS --cubical --safe --guardedness #-}
module PureLambda where

-- Open functions over keys and tickets at an ambient cut. Evaluation in
-- future contexts and readback produce beta-normal, eta-long syntax even
-- under binders. 'normalizes' supplies the source derivation; 'nf-invariant'
-- proves that every equation gives the same readback.
--
-- PureLambdaEmbedding.AtCut compiles these terms to the dependent resident
-- syntax, where a ticket inhabits F(k). General beta-eta conversion acts on
-- resident meanings; application-beta specifically produces D.Conv. The
-- independent clock path stays an argument of AtCut.normalize-capture.
open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import PureLambdaNormal public
open import PureLambdaSoundness public using (normalizes; readback-complete)
open import PureLambdaEquations public using (nf-invariant)
open import PureLambdaStability public using (normal-stable; normalization-idempotent)
open import PureLambdaCompare public using (nfDiscrete; nfSet)
import PureLambdaSubstitutions
open import PureLambdaCanonical public using (Presented; canonical-equivalence; canonical-substitute; canonical-rename)
import PureLambdaEmbedding

-- Positive results contain a derivation in the source equation system.
-- Negative results refute every possible derivation between the inputs.
decide-conversion : ∀ {Γ A} (t u : Term Γ A) → Dec (t ≈ u)
decide-conversion t u with nfDiscrete (nf t) (nf u)
... | yes p = yes (readback-complete t u p)
... | no  k = no (λ e → k (nf-invariant e))
