{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherArchiveExample where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Bool using (Bool; true; false; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (tt; tt*)
import ConversionSyntaxHigherArchive
import ConversionSyntaxHigherExample as Live
import ConversionSyntaxHigherExampleDomain as D

module A = ConversionSyntaxHigherArchive.Over.At D.Atom D.Edge D.ground
module L = A.L
module T = A.T
module P = A.Tree

-- Both origins see the very same rich frame. One selects its stored
-- issuer grant, while the other selects the recipient's current grant.
issuer recipient : A.Prompt
issuer = A.launch Live.Pinned.application Live.window
recipient = A.launch Live.Live.application Live.window

-- An actual closed λ-term consumes archives from any origin with this
-- result family. Packing a snapshot hides its origin from the caller.
consumer : ∀ B → T.Term L.ε (L.ground (A.packed B) L.⇒ L.ground (A.running B))
consumer B = T.lam (T.app (T.con (A.resumeᵒ B)) (T.var L.top))

capture : ∀ j n → T.Term L.ε (L.ground (A.receipt j n) L.⇒ L.ground (A.packed (A.result j)))
capture j n = T.lam (T.app (T.con (A.packᵒ j n)) (T.app (T.con (A.saveᵒ j n)) (T.var L.top)))

recorded : ∀ j n → A.Receipt j n → T.Term L.ε (L.ground (A.packed (A.result j)))
recorded j n α = T.app (capture j n) (T.con (A.seenᵒ j n α))

open-record : ∀ j n → A.Receipt j n → A.Running (A.result j)
open-record j n α = lower (A.evaluate (T.app (consumer (A.result j)) (recorded j n α)))

abstract
  exact : ∀ j n (α : A.Receipt j n) → open-record j n α ≡ A.Cut.after n (A.program j) α
  exact = A.save-resumes

-- Replay observes whether the pending code immediately returns a fresh
-- ticket. The observation uses the returned ticket at its own cut.
returns-fresh : A.Running D.Ticket → Bool
returns-fresh (w , P.ret v) = D.classify-tag w v
returns-fresh (w , P.call _ _) = false

incoming : D.Ticket D.new-cut → A.Receipt recipient 1
incoming v = v , tt*
known = D.old-result→new tt

module Here = D.Echo.At D.ground D.new-row

recipient-reads : (v : D.Ticket D.new-cut) →
  returns-fresh (open-record recipient 1 (incoming v)) ≡ D.classify-tag D.new-cut v
recipient-reads v = cong returns-fresh (exact recipient 1 (incoming v))
  ∙ cong (D.classify-tag D.new-cut) (Here.value-is-answer (v , tt*))

issuer-reads : (α : A.Receipt issuer 1) → returns-fresh (open-record issuer 1 α) ≡ false
issuer-reads (v , u) = cong returns-fresh (exact issuer 1 (v , u))

retained fresh : T.Term L.ε (L.ground (A.packed D.Ticket))
retained = recorded recipient 1 (incoming known)
fresh = recorded recipient 1 (incoming D.fresh)

-- These values have identical code, launching row, grant, and cut. Only
-- the first reply differs. One λ-context resumes both, and their machines
-- return different fresh-ticket observations.
separates : A.evaluate retained ≡ A.evaluate fresh → ⊥
separates p = false≢true (sym (recipient-reads known)
  ∙ cong (λ snap → returns-fresh (A.open-image snap)) p ∙ recipient-reads D.fresh)

inequivalent : retained T.≈ fresh → ⊥
inequivalent p = separates (A.Eval.invariant p tt*)

-- The origin already includes the complete source expression and launching
-- row. Saving that whole origin and the checkpoint depth still loses a
-- distinction that this one client can observe.
no-origin-only-summary : (decode : A.Prompt → ℕ → Bool) →
  ((snap : A.Packed D.Ticket) →
    decode (A.Packed.origin snap) (A.Packed.count snap) ≡ returns-fresh (A.open-image snap)) → ⊥
no-origin-only-summary decode correct = false≢true (sym (recipient-reads known)
  ∙ sym (correct (A.evaluate retained)) ∙ correct (A.evaluate fresh) ∙ recipient-reads D.fresh)

-- Quantification includes every possible request reply at the issuer.
-- A change of grant is legitimate, yet no archived issuer branch supplies
-- the fresh behavior of the chosen recipient screenshot.
legacy-misses : (α : A.Receipt issuer 1) →
  returns-fresh (open-record issuer 1 α) ≡ returns-fresh (open-record recipient 1 (incoming D.fresh)) → ⊥
legacy-misses α p = false≢true (sym (issuer-reads α) ∙ p ∙ recipient-reads D.fresh)
