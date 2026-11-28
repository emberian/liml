{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeBranchGrantWord where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit.Base using (Unit)
import GenerativeObservationRouting as R
import GenerativeObservationPermission as Permits
import GenerativeObservationGrantGrowth as Grant
import GenerativeSequenceBranchWords as Methods
import GenerativeSequenceRouting as Saved
import GenerativeBranchRun
import GenerativeBranchDepth
import GenerativeBranchRouting as Source
import GenerativeBranchGrantDepth as Grown
import GenerativeBranchWordImage as Image
import GenerativeBranchWordsExecution

private
  Answers = λ (k : Bool) (_ : Unit) → R.Answer k
  table = Permits.install R.Method Bool Unit Answers Grant.installed
  module M = GenerativeBranchRun.Model R.Method Bool Unit Answers
  module D = GenerativeBranchDepth.Model R.Method Bool Unit Answers
  module P = M.Installed.P table
  module VM = GenerativeBranchWordsExecution.Protocol.Model.Installed Methods.names Bool Unit Answers table using (receive; sound)

-- Histories may move over arbitrary paths of method installations, physical
-- cuts and programs. The number of ordinary requests is an observable
-- on their joint total space.
History : Type₁
History = Σ[ t ∈ M.M.Installation ] Σ[ c ∈ Bool ] Σ[ p ∈ M.Installed.Resident t c ]
  M.Installed.P.Play t p

calls : History → ℕ
calls (t , c , p , h) = D.Installed.calls t p h

module Vat (ok : Image.Wire.Accepted R.cut Image.words) where
  resident = VM.receive ok (R.ρ , R.origin) false

  private
    line = VM.sound Saved.valid Source.source ok (R.ρ , R.origin) false
    land = transport (λ i → P.Play (line i))
    carried : (h : P.Play Grown.program) →
      Path History (table , false , Grown.program , h) (table , false , resident , land h)
    carried h i = table , false , line i , transport-filler (λ j → P.Play (line j)) h i

  old : History
  old = table , false , resident , land Grown.original

  fresh : Bool → History
  fresh b = table , false , resident , land (Grown.added b)

  old-depth : calls old ≡ 1
  old-depth = sym (cong calls (carried Grown.original)) ∙ Grown.original-depth

  fresh-depth : (b : Bool) → calls (fresh b) ≡ 2
  fresh-depth b = sym (cong calls (carried (Grown.added b))) ∙ Grown.added-depth b

  -- Independent receipts may reopen the program through nontrivial
  -- evidence paths. Even a change of installation or clock cannot turn
  -- the old complete run into either new complete run along a path.
  distinct : (b : Bool) → old ≡ fresh b → ⊥
  distinct b path = false≢true (cong Source.at-least-two
    (sym old-depth ∙ cong calls path ∙ fresh-depth b))
