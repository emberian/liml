{-# OPTIONS --cubical --safe --guardedness #-}
module NormalizationOmniscience where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.HLevels using (isSet→)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Bool.Properties using (isSetBool)
open import Cubical.Data.Nat.Base using (ℕ; zero)
open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Data.Nat.Order using (pred-≤-pred; ≤0→≡0)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Maybe.Base using (just)
open import Cubical.Data.Unit.Base using (Unit)
import Cubical.Data.Empty.Base as Empty
open import Cubical.Relation.Nullary.Base using (Dec; yes; no)
open import Cubical.Relation.Nullary.Properties using (isPropDec)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
import ImageNormalization
import LiteralOmniscience as O

module N = ImageNormalization.At ℕ (λ _ → Unit) (λ _ _ → zero)
module B = N.Scope O.Γ (λ _ → zero) (λ _ → O.M.Flag)
module R = B.Normalize B.constructorTag
module S = O.S
module M = O.M

-- Classifying the constructor through its ambient type lines always gives
-- the tag true, even when the endpoint has a nonconstant Boolean section.
guard-tag : (f : ℕ → Bool) → N.literal (snd (O.guard f)) ≡ just true
guard-tag f i = N.literal (transport-filler
  (λ j → M.Tm O.G (λ g → O.twist (f (snd g)) j)
                  (λ g → O.bit-along (f (snd g)) j)) M.trueT (~ i))

example : (ℕ → Bool) → S.Raw
example f = O.body (O.guard f)

tag-result : (f : ℕ → Bool) → R.nf (example f) ≡ O.yesBody
tag-result f i = B.select (snd (O.guard f)) (guard-tag f i) O.yesBody O.noBody

-- Genuine steps preserve this tag-based observer, although the observer
-- need not produce a reachable endpoint on all Raw. A target of weight
-- zero agrees with its observation because it must already be a leaf.
zero-weight-fixed : (b : S.Raw) → B.T.weight b ≡ zero → R.nf b ≡ b
zero-weight-fixed (M.finish _) _ = refl
zero-weight-fixed (M.choose _ _) p = Empty.rec (snotz p)
zero-weight-fixed (M.demand _ _ _ _) _ = refl

first-step→zeros : (f : ℕ → Bool) {b : S.Raw} → S.Step (example f) b → f ≡ O.all-false
first-step→zeros f {b} step =
  O.program→zeros f (S.edge step ∙ cong S.node target)
  where
  target : b ≡ O.yesBody
  target = sym (zero-weight-fixed b (≤0→≡0 (pred-≤-pred (B.T.decreases step))))
         ∙ sym (R.preserves step) ∙ tag-result f

zeros→first-step : (f : ℕ → Bool) → f ≡ O.all-false → S.Step (example f) O.yesBody
zeros→first-step f zeros =
  subst (λ h → S.Step (O.body h) O.yesBody) (sym (O.zeros→guard f zeros))
        (S.β-true O.yesBody O.noBody)

next→verdict : (f : ℕ → Bool) → B.Next (example f) → Dec (f ≡ O.all-false)
next→verdict f (inl (_ , step)) = yes (first-step→zeros f step)
next→verdict f (inr normal) = no (λ zeros → normal (zeros→first-step f zeros))

-- A trace ending in an irreducible resident suffices. Neither uniqueness
-- nor decidable equality of endpoints appears in this implication.
reachable-normalization→WLPO : ((a : S.Raw) → B.Result a) → O.SequenceWLPO
reachable-normalization→WLPO normalize f =
  next→verdict f (B.first-choice (example f) (normalize (example f)))

-- The verdict is a proposition. Even mere existence, formulated with
-- propositional truncation instead of double negation, gives this bound.
mere-reachable-normalization→WLPO : ((a : S.Raw) → ∥ B.Result a ∥₁) → O.SequenceWLPO
mere-reachable-normalization→WLPO exists f =
  PT.rec (isPropDec (isSet→ isSetBool f O.all-false))
         (λ r → next→verdict f (B.first-choice (example f) r)) (exists (example f))
