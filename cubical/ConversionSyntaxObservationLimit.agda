{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxObservationLimit where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEq; invEquiv; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (hProp)
open import Cubical.Data.Empty as Empty using (⊥; isProp⊥)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit; isSetUnit)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Sigma.Base using (_×_)
import ConversionSyntax as Source
import ConversionSyntaxObservation as Experiment
import ConversionSyntaxObservationLanguage as Languages
import ResidentProtocol as RP

-- The clock always answers. An observer can take any finite number of
-- ticks and still see a pending tick. Every bounded batch of experiments
-- is executable, yet no well-founded resident realizes the whole language.
clock : RP.Signature ℓ-zero ℓ-zero ℓ-zero
RP.Signature.World clock = Unit
RP.Signature.Command clock _ = Unit
RP.Signature.Answer clock _ _ = Unit
RP.Signature.next clock _ _ _ = tt

Result = λ (_ : Unit) → Unit
module K = Source.Language clock
module O = Experiment.For clock Result
module D = Languages.For clock Result (λ _ → isSetUnit) (λ _ → isSetUnit)
module L = D.Languages ℓ-zero

always : ∀ {x} → L.Lang x
always (O.returns _) = ⊥ , isProp⊥
always (O.waiting _) = Unit , isPropUnit
always (O.offer _ _ t) = always t

-- The root and every reachable derivative satisfy the local pending rule.
prefix-closed : ∀ {x} → L.PrefixClosed (always {x})
prefix-closed o v t h = tt

derivative-is-same : L.derivative (always {tt}) tt tt ≡ always
derivative-is-same = refl

private
  ticks : ℕ → K.Script Result tt
  ticks zero = K.pure tt
  ticks (suc n) = K.request tt λ _ → ticks n

-- Depth counts offered replies. Inspecting the current pending operation
-- or returned value uses no additional replies.
Fits : ℕ → O.Probe tt → Type₀
Fits n (O.returns _) = Unit
Fits n (O.waiting _) = Unit
Fits zero (O.offer _ _ _) = ⊥
Fits (suc n) (O.offer _ _ t) = Fits n t

depth : (t : O.Probe tt) → Σ[ n ∈ ℕ ] Fits n t
depth (O.returns _) = zero , tt
depth (O.waiting _) = zero , tt
depth (O.offer _ _ t) = suc (fst (depth t)) , snd (depth t)

finite-window : (n : ℕ) (t : O.Probe tt) → Fits n t →
                always t .fst ≃ O.Match (K.normal (ticks (suc n))) t
finite-window n (O.returns b) _ = propBiimpl→Equiv isProp⊥ (D.fact (K.normal (ticks (suc n))) (O.returns b)) lift lower
finite-window n (O.waiting tt) _ = propBiimpl→Equiv isPropUnit (D.fact (K.normal (ticks (suc n))) (O.waiting tt)) (λ _ → lift refl) (λ _ → tt)
finite-window zero (O.offer _ _ _) ()
finite-window (suc n) (O.offer tt tt t) bound =
  finite-window n t bound ∙ₑ invEquiv (O.advance (λ _ → isSetUnit) tt
    (λ _ → K.normal (ticks (suc n))) tt t)

-- The separating experiment is computed from the rival resident. It
-- follows tick replies to that resident's first return, including its value.
distinguish : (p : K.P.Program Result tt) →
              Σ[ t ∈ O.Probe tt ] (O.Match p t × (always t .fst → ⊥))
distinguish (K.P.ret b) = O.returns b , lift refl , λ ()
distinguish (K.P.call tt k) with distinguish (k tt)
... | t , accepts , rejects = O.offer tt tt t ,
  invEq (O.advance (λ _ → isSetUnit) tt k tt t) accepts , rejects

no-realization : L.Realization (always {tt}) → ⊥
no-realization (p , exact) with distinguish p
... | t , accepts , rejects = rejects (invEq (exact t) accepts)

no-grammar : L.Grammar (always {tt}) → ⊥
no-grammar g = no-realization (L.build g , L.correct g)

no-source : (s : K.Script Result tt) → L.Represents always (K.normal s) → ⊥
no-source s faithful = no-realization (K.normal s , faithful)
