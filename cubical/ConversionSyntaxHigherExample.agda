{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherExample where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Maybe.Base using (just)
import ConversionSyntaxHigher
import ConversionSyntaxHigherExampleDomain as D
import ConversionSyntaxHigherExampleImage as Archive
import ConversionSyntaxOperandsExecution

module S = D.S
module P = D.Run.L.P
module H = ConversionSyntaxHigher.Over D.Atom D.Edge
module L = H.L
module T = H.T
module Backend = H.P.For ℓ-zero
module VM = ConversionSyntaxOperandsExecution.Over.At D.Atom D.Edge ℓ-zero D.ground

-- Recipients have an additional local flag. The splice projects it away
-- and retrieves the grant and current port from this recipient's frame.
Recipient = D.Γ S.▻ S.bool D.Γ
select : S.Sub Recipient D.Γ
select = S.drop

old-frame new-frame : D.M.Env Recipient
old-frame = D.old-row , lift false
new-frame = D.new-row , lift true

-- The higher-order argument is program syntax. It is put under a genuine
-- lexical substitution before any recipient row or reply is supplied.
Input = L.ground (H.script D.Γ D.now D.Echo.output)
module Use {Δ} (σ : S.Sub Δ D.Γ) where
  Output = L.ground (H.script Δ (S.at D.now σ) (S.pull D.Echo.output (S.lift-name σ)))
  adapt : T.Term L.ε (Input L.⇒ Output)
  adapt = T.lam (T.app (T.con (H.spliceᵒ σ)) (T.var L.top))
  application : T.Term L.ε Output
  application = T.app adapt (T.con (H.quoteᵒ D.resident))
  staged = H.stage application
  instructions = Backend.compile-plan staged

  abstract
    recipient-law : (δ : D.M.Env Δ) →
      VM.run instructions δ ≡ D.Run.run D.resident (D.M.env σ δ)
    recipient-law δ = VM.adequate instructions δ ∙ Backend.At.compile-exact D.ground staged δ

module Simple = Use select
open Simple using (instructions)
at-old : P.Program D.Ticket D.old-cut
at-old = VM.run instructions old-frame
at-new : P.Program D.Ticket D.new-cut
at-new = VM.run instructions new-frame

abstract
  recipient-law : (γ : D.M.Env D.Γ) (flag : Lift {j = ℓ-zero} Bool) →
    VM.run instructions (γ , flag) ≡ D.Run.run D.resident γ
  recipient-law γ flag = Simple.recipient-law (γ , flag)
  at-old-source : at-old ≡ D.old-program
  at-old-source = recipient-law D.old-row (lift false)
  at-new-source : at-new ≡ D.new-program
  at-new-source = recipient-law D.new-row (lift true)

local-flag-independent : (γ : D.M.Env D.Γ) (u v : Lift {j = ℓ-zero} Bool) →
  VM.run instructions (γ , u) ≡ VM.run instructions (γ , v)
local-flag-independent γ u v = recipient-law γ u ∙ sym (recipient-law γ v)

old-offer : D.query-head at-old ≡ just (D.old-cut , false)
old-offer = cong D.query-head at-old-source ∙ D.old-head
new-offer : D.query-head at-new ≡ just (D.new-cut , true)
new-offer = cong D.query-head at-new-source ∙ D.new-head

observed : ∀ {w} (p : P.Program D.Ticket w) → P.Play p → Bool
observed p ρ = D.classify-tag (P.end p ρ) (P.value p ρ)

legacy-output : (ρ : P.Play at-old) → observed at-old ρ ≡ false
legacy-output ρ = (λ i → observed (at-old-source i) (subst-filler P.Play at-old-source ρ i))
  ∙ D.all-old-tags (subst P.Play at-old-source ρ)

new-receipt : P.Play at-new
new-receipt = subst P.Play (sym at-new-source) D.fresh-run
fresh-output : observed at-new new-receipt ≡ true
fresh-output = sym (λ i → observed (at-new-source (~ i)) (subst-filler P.Play (sym at-new-source) D.fresh-run i))
  ∙ D.fresh-tag

-- Replay an actual execution of the higher-order application by carrying
-- its received ticket through the chart and resuming the recipient program.
replay : P.Play at-old → P.Play at-new
replay ρ = subst P.Play (sym at-new-source) (D.replay (subst P.Play at-old-source ρ))

replay-output : (ρ : P.Play at-old) →
  Archive.H.readAt at-new (replay ρ) ≡
    (D.new-cut , D.old-result→new (P.value D.old-program (subst P.Play at-old-source ρ)))
replay-output ρ =
  sym (λ i → Archive.H.readAt (at-new-source (~ i))
    (subst-filler P.Play (sym at-new-source) (D.replay old) i))
  ∙ cong arrived (sym (D.replay-output old))
  where
  old = subst P.Play at-old-source ρ
  arrived : D.Ticket D.new-cut → Σ D.World D.Ticket
  arrived v = D.new-cut , v

-- The saved image in Archive already received the fresh answer. No run
-- of the re-applied program at the legacy cut can return that observable.
frozen-output : observed Archive.resumed Archive.run-image ≡ true
frozen-output = cong (λ p → D.classify-tag (fst p) (snd p)) Archive.captured-fresh

missing : (ρ : P.Play at-old) →
  observed at-old ρ ≡ observed Archive.resumed Archive.run-image → ⊥
missing ρ h = false≢true (sym (legacy-output ρ) ∙ h ∙ frozen-output)

-- Both choices can also coexist in one frame. The outer bindings still
-- describe the issuer; the last two cells are the current cut and grant.
name-map : S.Sub (S.names D.Γ) D.base
name-map = S.lift-name S.terminal
Window = S.names D.Γ S.▻ S.pull D.grant name-map
pinned live : S.Sub Window D.Γ
pinned = S.comp S.drop-name S.drop
live = S.lift-sub name-map D.grant
window : D.M.Env Window
window = (D.old-row , D.new-cut) , true

module Pinned = Use pinned
module Live = Use live
issuer-offer : D.query-head (VM.run Pinned.instructions window) ≡ just (D.old-cut , false)
issuer-offer = cong D.query-head (Pinned.recipient-law window) ∙ D.old-head
recipient-offer : D.query-head (VM.run Live.instructions window) ≡ just (D.new-cut , true)
recipient-offer = cong D.query-head (Live.recipient-law window) ∙ D.new-head
