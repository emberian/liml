{-# OPTIONS --cubical --safe --guardedness #-}
module ChartProofExpressivity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.HLevels using (isSetΠ; isSetΣSndProp; isOfHLevelRespectEquiv)
open import Cubical.Foundations.Equiv using (invEquiv)
open import Cubical.Data.Int.Properties using (isSetℤ)
open import Cubical.Data.Sigma.Properties using (Σ≡Prop)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
import CircleChartPolicy as C
import ChartProofTransformer as P
import ChartProofTails as T
import ChartProofMaterialization as M

-- Quotient only the authored editors by their behavior in circle charts.
-- A chart here admits every pointed reorientation of the observed clock.
Classes = P.Program SQ./ (λ p q → P.policy p ≡ P.policy q)

Admitted = Σ[ q ∈ C.Policies ] PT.∥ T.Bound (fst C.tables q) ∥₁

private
  policy-set : isSet C.Policies
  policy-set = isOfHLevelRespectEquiv 2 (invEquiv C.tables) (isSetΠ (λ _ → isSetℤ))

  admitted-set : isSet Admitted
  admitted-set = isSetΣSndProp policy-set (λ _ → PT.squash₁)

forget : Classes → Admitted
forget = SQ.rec admitted-set (λ p → P.policy p , PT.∣ T.bound p ∣₁)
  (λ p q → Σ≡Prop (λ _ → PT.squash₁))

-- A vat given any explicit cutoff can build the concrete source with
-- M.source. Knowing only that some bound exists still determines its
-- entire class, because every materialization installs the same policy.
compile : Admitted → Classes
compile (q , b) = PT.rec→Set SQ.squash/ (λ a → SQ.[ fst (M.source a) ])
  (λ a c → SQ.eq/ _ _ (M.installs q a ∙ sym (M.installs q c))) b

exact : Classes ≃ Admitted
exact = isoToEquiv (iso forget compile agrees returns)
  where
  agrees : (r : Admitted) → forget (compile r) ≡ r
  agrees (q , h) = PT.elim {P = λ b → forget (compile (q , b)) ≡ (q , b)}
    (λ b → admitted-set (forget (compile (q , b))) (q , b))
    (λ a → Σ≡Prop (λ _ → PT.squash₁) (M.installs q a)) h

  returns : (r : Classes) → compile (forget r) ≡ r
  returns = SQ.elimProp (λ _ → SQ.squash/ _ _)
    (λ p → SQ.eq/ _ p (M.installs (P.policy p) (T.bound p)))
