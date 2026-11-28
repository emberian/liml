{-# OPTIONS --cubical --safe --guardedness #-}
module OpenImagePacket where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-contractFst)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Agda.Builtin.Nat using (_==_; _<_)
open import Cubical.Data.Bool.Base using (Bool; false; true; _and_; not; if_then_else_)
open import Cubical.Data.List.Base using (List; []; _∷_; map; length)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
open import Cubical.Data.Sigma.Base using (_×_)
open import OpenImageSyntax
import OpenImageWire as W
import OpenImageReceipt as O
import OpenImageReplay as R
import OpenImageMachine as M
import OpenImageFrontier as F
import OpenImageReplayFrontier as RF

private
  every : ∀ {a} {A : Type a} → (A → Bool) → List A → Bool
  every p [] = true
  every p (x ∷ xs) = p x and every p xs

  distinct : List ℕ → Bool
  distinct [] = true
  distinct (i ∷ t) = not (hasGrant i t) and distinct t

  nodeOK : ℕ → Op → Bool
  nodeOK n (stop _ _ _) = true
  nodeOK n (put _ _ _ _) = true
  nodeOK n (ask k arms def) =
    (def < n) and distinct (map fst arms) and every (λ arm → snd arm < n) arms

imageOK : Code → ℕ → Bool
imageOK code entry = (entry < length code) and every (nodeOK (length code)) code

valid : W.Packet → Bool
valid p = imageOK (W.original p) (W.entry p) and imageOK (W.edited p) (W.entry p)
          and distinct (map fst (W.facts p))

private
  self : (n : ℕ) → (n == n) ≡ true
  self zero = refl
  self (suc n) = self n

  checked? : ∀ {o e fs i j t} (s : R.Scan o e fs i j t) → Bool
  checked? R.end = true
  checked? (R.oldChanged _) = false
  checked? (R.newChanged _ _) = false
  checked? (R.revoked _ _ _) = false
  checked? (R.keep _ _ _ s) = checked? s

  accepted : ∀ {o e fs i j t} (s : R.Scan o e fs i j t) → R.complete s → checked? s ≡ true
  accepted R.end _ = refl
  accepted (R.oldChanged _) ()
  accepted (R.newChanged _ _) ()
  accepted (R.revoked _ _ _) ()
  accepted (R.keep _ _ _ s) h = accepted s h

module Packet (p : W.Packet) where
  open W.Packet p
  module T = M.Table facts grants
  module Drive = T.Running edited

  scan : (t : Tape) → R.Scan original edited facts entry entry t
  scan t = R.validate original edited facts entry entry t
  archive = scan recorded

  resume : ℕ → ℕ → Tape → Tape × M.Outcome
  resume _ = Drive.drive fuel

  result : O.Receipt
  result = if valid p then O.report archive resume else O.malformed

  -- Run the very same image validator as the stored scan on what the
  -- active instrument actually saw. A budget or matching endpoint alone
  -- cannot supply the revised PC. Check both that the scan completed and
  -- that its source address agrees with the captured open operation.
  capability : Tape → Code → ℕ → Maybe ℕ
  capability w _ cursor = if (cursor == R.oldPC s) and checked? s then just (R.newPC s) else nothing
    where s = scan w

  module Old = F.Image (λ _ q → findKey q facts) (λ _ gr → hasGrant gr grants) original

  module Active (unused : ℕ) where
    depth = length recorded
    module D = Old.Saved depth unused entry [] (λ _ → Maybe ℕ) capability
    client : (w : Tape) → Maybe ℕ → T.P.Program T.returns w
    client w nothing = T.P.ret M.bad
    client w (just cursor) = Drive.expand fuel cursor w
    resident = D.D.intervene client

    module Accepted (ok : valid p ≡ true) (full : R.complete archive) where
      private
        fits : R.Fit original edited facts entry entry recorded (R.oldPC archive) (R.newPC archive)
        fits = subst (λ t → R.Fit original edited facts entry entry t (R.oldPC archive) (R.newPC archive))
                     (R.full-tape archive full) (R.prefix-fit archive)

        site : Old.checkpoint depth entry [] ≡ (recorded , R.oldPC archive)
        site = RF.Table.supported-prefix original facts grants entry [] recorded (R.oldPC archive)
                               (fst fits) (snd (snd fits))

        cap : capability recorded original (R.oldPC archive) ≡ just (R.newPC archive)
        cap i = if (self (R.oldPC archive) i and accepted archive full i)
                  then just (R.newPC archive) else nothing

        exported : D.real ≡ (recorded , just (R.newPC archive))
        exported = cong D.exposed site ∙ (λ i → recorded , cap i)

        returned : result ≡ O.packOutcome (Drive.drive fuel (R.newPC archive) recorded)
        returned = (λ i → if ok i then O.report archive resume else O.malformed)
                   ∙ O.report-complete archive full resume ∙
                     cong (λ t → O.packOutcome (Drive.drive fuel (R.newPC archive) t)) (R.full-tape archive full)

      -- All live observations of the raw receipt body, including proof
      -- objects depending on its word, classify exactly the observations
      -- of the interpreted in-flight edit. The future horizon of the
      -- *replaced* code is arbitrary and never borrowed by the replacement.
      observation : ∀ {q} (Q : W.Words → Type q) →
        T.E.C.Obs resident (λ r → Q (O.save (O.packOutcome r))) ≃ Q (O.save result)
      observation Q = D.edit-adequate client test
        ∙ₑ pathToEquiv (cong (λ f → T.E.C.Obs (client (fst f) (snd f)) test) exported)
        ∙ₑ Σ-contractFst ctr
        ∙ₑ pathToEquiv (cong test (Drive.faithful fuel (R.newPC archive) recorded (fst ctr)))
        ∙ₑ pathToEquiv (cong (λ r → Q (O.save r)) (sym returned))
        where
        test = λ w → Q (O.save (O.packOutcome w))
        ctr = Drive.unique fuel (R.newPC archive) recorded

private
  execute : Maybe W.Packet → W.Words
  execute nothing = O.save O.malformed
  execute (just p) = O.save (Packet.result p)

run27 : W.Words → W.Words
run27 ws = execute (W.load ws)

-- The packet itself may have arrived as arbitrary words. Static and
-- current-cut validation are explicit hypotheses for entry into the
-- editable resident, with distinct refusal receipts in run27.
module Loaded (ws : W.Words) (p : W.Packet) (hit : W.load ws ≡ just p)
              (ok : valid p ≡ true) (full : R.complete (Packet.archive p)) (unused : ℕ) where
  module H = Packet.Active p unused
  module T = Packet.T p
  boundary : ∀ {q} (Q : W.Words → Type q) →
    T.E.C.Obs H.resident (λ r → Q (O.save (O.packOutcome r))) ≃ Q (run27 ws)
  boundary Q = H.Accepted.observation ok full Q ∙ₑ pathToEquiv (cong Q (sym (cong execute hit)))

  receipt : T.P.Play H.resident → W.Words
  receipt u = O.save (O.packOutcome (T.E.C.readAt H.resident u))

  every-play : (u : T.P.Play H.resident) → receipt u ≡ run27 ws
  every-play u = fst (boundary (λ answer → receipt u ≡ answer)) (u , refl)

  realizes : Σ[ u ∈ T.P.Play H.resident ] receipt u ≡ run27 ws
  realizes = fst (invEquiv (boundary (λ word → word ≡ run27 ws))) refl

module Relocated (unused : ℕ) where
  module Demo = O.Relocation
  open import Cubical.Data.Unit.Base using (tt)
  module Result = Loaded Demo.input Demo.packet Demo.reads refl tt unused

  -- The original PC after key 7 is 1. The same receipt selects PC 2
  -- in the installed image, whose response includes a new query for 8.
  -- Even the proof of observation factors through the live intervention.
  concrete : (u : Result.T.P.Play Result.H.resident) → Result.receipt u ≡ Demo.output
  concrete u = Result.every-play u
