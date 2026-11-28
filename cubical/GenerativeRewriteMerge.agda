{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRewriteMerge where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; invEq; fiber)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma using (_×_; Σ-contractFst)
open import Cubical.Data.Int using (ℤ; discreteℤ)
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Cubical.Data.Bool using (Bool; true; false; not≢const)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Unit using (Unit; tt; Unit*; tt*; isContrUnit*)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr)
open import Cubical.HITs.S1 using (S¹; base; loop; rotLoop; isConnectedS¹; Iso-basedΩS¹-ℤ)
import Cubical.HITs.PropositionalTruncation as Trunc
import PureLambdaNormal as L
import GenerativePinnedPacket as Packet
import GenerativeEmbedding
import GenerativeCutRealization
import GenerativeRewriteGrowth
import GenerativeSemanticEta
import GenerativeReadback as R
import TwoPort as Port
open import ResidentCustodyFork using (diagonal)

-- A single turn in a circle-valued warrant is observable at every receipt.
-- At base it acts by the address swap; connectedness extends the test.
private
  dial : S¹ → Port.TwoPort
  dial base = Port.standard
  dial (loop i) = Port.swap i

  essential : (x : S¹) → rotLoop x ≡ refl → ⊥
  essential x = Trunc.rec (isPropΠ (λ _ → isProp⊥))
    (λ p → subst (λ z → rotLoop z ≡ refl → ⊥) p at-base) (isConnectedS¹ x)
    where
    at-base : loop ≡ refl → ⊥
    at-base h = not≢const false (sym (Port.rename false)
      ∙ cong (λ q → subst Port.Address (cong dial q) false) h
      ∙ substRefl {B = Port.Address} {x = Port.standard} false)

  Answers : Unit → Unit → Type₀
  Answers _ _ = S¹
  module E = GenerativeEmbedding.Model Unit Unit Answers using (module D)
  module X = GenerativeCutRealization.Model Unit Unit Answers using (Due; run)
  module H = GenerativeRewriteGrowth.Model Unit Unit Answers using (module At)
  module Eta = GenerativeSemanticEta.Model Unit Unit Answers using (pair-eta)
  open Packet using (Γ; S; Payload; body; derivation; ok)

  δ : E.D.Env Γ
  δ L.vz = tt
  δ (L.vs L.vz) = tt

  due : X.Due S δ
  due = (tt* , tt*) , base

  left : Bool → Bool
  left x = x
  right : Bool → Unit
  right _ = tt
  Joined = Pushout left right

  expanded = R.pair-eta ok derivation
  module At = H.At ok derivation expanded (L.eq-eta-pair body) left right
    (λ _ → δ) (λ _ → due) using (Execution; canonical; survivors)

  target = X.run ok expanded δ due
  plain = At.canonical (Eta.pair-eta ok derivation) (inr tt)
  turn : target ≡ target
  turn i = fst target , rotLoop (snd target) i

-- Both old cases paid the same telescope. They retain the same source
-- and expanded code and the same returned values. The second case
-- also saved a full turn in the path of the returned warrant.
saved : (b : Bool) → At.Execution (inl b)
saved false = plain
saved true = plain ∙ turn

-- A common fresh case would identify both old paths. Cancelling the
-- shared authored rewrite would contract the added circle turn.
no-common-extension : fiber (λ (s : (z : Joined) → At.Execution z) b → s (inl b)) saved → ⊥
no-common-extension live = essential (snd target) (cong (cong snd) without-turn)
  where
  fresh = fst (At.survivors saved) live
  same = snd fresh true ∙ sym (snd fresh false)
  without-turn : turn ≡ refl
  without-turn = invEq (congEquiv (compPathlEquiv plain)) (same ∙ rUnit plain)

-- Every saved trace of this actual rewrite has an integer coordinate.
-- Remove the canonical rewrite, project away the unit-valued key
-- evidence, and read the winding number at the arriving circle point.
Trace = At.Execution (inr tt)

private
  address : (Unit* {ℓ-zero} × S¹) ≃ S¹
  address = Σ-contractFst isContrUnit*

trace-number : Trace ≃ ℤ
trace-number = invEquiv (compPathlEquiv plain) ∙ₑ congEquiv address
  ∙ₑ isoToEquiv (Iso-basedΩS¹-ℤ _)

Regrafts : (Bool → Trace) → Type₀
Regrafts paths = fiber (λ (p : (z : Joined) → At.Execution z) v → p (inl v)) paths

private
  -- The one fresh vertex has to meet both saved paths. Reading those
  -- two seam tracks presents precisely the fiber of the diagonal map.
  to-diagonal : (paths : Bool → Trace) →
    (Σ[ u ∈ (Unit → Trace) ] ((v : Bool) → paths v ≡ u tt)) ≃
    fiber (λ (v : Trace) → v , v) (paths false , paths true)
  to-diagonal paths = isoToEquiv (iso forward back (λ _ → refl) recover)
    where
    Residual = Σ[ u ∈ (Unit → Trace) ] ((v : Bool) → paths v ≡ u tt)
    Diag = fiber (λ (v : Trace) → v , v) (paths false , paths true)
    forward : Residual → Diag
    forward (u , seams) = u tt , λ i → seams false (~ i) , seams true (~ i)
    back : Diag → Residual
    back (v , p) = (λ _ → v) , λ { false i → fst (p (~ i)) ; true i → snd (p (~ i)) }

    recover : (x : Residual) → back (forward x) ≡ x
    recover (u , seams) i = funExt (λ { tt → refl }) i , λ v → sides v i
      where
      sides : (v : Bool) → snd (back (forward (u , seams))) v ≡ seams v
      sides false = refl
      sides true = refl

-- Matching winding numbers classifies the space of repairs itself.
-- A positive decision supplies the new witness and both gluing paths.
merge-by-winding : (paths : Bool → Trace) → Regrafts paths ≃
  (fst trace-number (paths false) ≡ fst trace-number (paths true))
merge-by-winding paths = At.survivors paths ∙ₑ to-diagonal paths
  ∙ₑ diagonal (paths false) (paths true) ∙ₑ congEquiv trace-number

decide-regraft : (paths : Bool → Trace) → Dec (Regrafts paths)
decide-regraft paths with discreteℤ (fst trace-number (paths false)) (fst trace-number (paths true))
... | yes same = yes (invEq (merge-by-winding paths) same)
... | no apart = no (λ repair → apart (fst (merge-by-winding paths) repair))
