{-# OPTIONS --cubical --safe --guardedness #-}
module ClockProofWireRegraft where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Bool.Base using (_≟_)
open import Cubical.Data.Empty as Empty using (⊥; isProp⊥)
open import Cubical.Data.Int.Properties using (discreteℤ)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import Cubical.Data.Maybe.Properties using (just-inj; isOfHLevelMaybe)
open import Cubical.Data.Nat using (ℕ; isSetℕ; znots)
open import Cubical.Relation.Nullary.Base using (Dec; yes; no)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁; ∣_∣₁; squash₁)
open import OpenImageWire using (Words)
import ClockProofTransformer as P
import ClockProofWireMachine as M
import CompiledClockProgramRegraft as C
import ReflectedClockProofProgram as T
import ReflectedClockCoalescence as R
import RequestClockSheetGrowth as G

-- Looking at these fields of a rejection or a handshake yields no bit.
whole projected : Words → Maybe ℕ
whole (2 ∷ _ ∷ _ ∷ full ∷ part ∷ []) = just full
whole _ = nothing
projected (2 ∷ _ ∷ _ ∷ full ∷ part ∷ []) = just part
projected _ = nothing

private
  denies : ∀ {ℓ} {A : Type ℓ} (d : Dec A) → (A → ⊥) → M.bit d ≡ 0
  denies (no _) _ = refl
  denies (yes a) reject = Empty.rec (reject a)

module Gate {ℓ k} {E : Type ℓ} {A : Type k} (d : Dec A) (build : A → E)
  (require : E → A) (field-value : Maybe ℕ) (read : field-value ≡ just (M.bit d)) where

  recover : field-value ≡ just 1 → E
  recover hit = build (M.satisfied d (just-inj _ _ (sym read ∙ hit)))

  certify : E → field-value ≡ just 1
  certify e = read ∙ cong just (M.confirms d (require e))

  reject : field-value ≡ just 0 → E → ⊥
  reject hit e = znots (just-inj _ _ (sym hit ∙ certify e))

  -- The bit completely determines inhabitation. A positive bit also
  -- reconstructs one actual witness via recover. Distinct higher
  -- witnesses need not be identified by the observer.
  positive : (field-value ≡ just 1) ≃ ∥ E ∥₁
  positive = propBiimpl→Equiv (isOfHLevelMaybe 0 isSetℕ _ _) squash₁
    (λ h → ∣ recover h ∣₁) (PT.rec (isOfHLevelMaybe 0 isSetℕ _ _) certify)

  negative : (field-value ≡ just 0) ≃ (E → ⊥)
  negative = propBiimpl→Equiv (isOfHLevelMaybe 0 isSetℕ _ _)
    (isPropΠ λ _ → isProp⊥) reject (λ deny → read ∙ cong just (denies d (λ a → deny (build a))))

-- The request may come from any remote encoder. Success of the canonical
-- parser links its entire byte-free word stream to the two source proofs.
module Received (f g : P.Program) (a b : T.Offered) (w : Words)
  (parsed : M.decode w ≡ just (M.compare-packet f (T.original a) g (T.original b))) where
  module H = C.Handoff f g a b

  receipt : M.machine w ≡ M.compare-response H.left H.right
  receipt = snd (M.received w parsed)

  module Full = Gate (discreteℤ H.left H.right) H.full H.requires
    (whole (M.machine w)) (cong whole receipt)

  module Projected = Gate (G.odd H.left ≟ G.odd H.right) H.project H.project-requires
    (projected (M.machine w)) (cong projected receipt)

  -- The two positive certificates need different constructions. These
  -- statements expose the actual suspended resident and its projected
  -- reply so callers can immediately resume with the recovered evidence.
  regraft : whole (M.machine w) ≡ just 1 → R.Merge.Regrafts H.s H.t
  regraft = Full.recover

  project : projected (M.machine w) ≡ just 1 → R.projected H.s ≡ R.projected H.t
  project = Projected.recover
