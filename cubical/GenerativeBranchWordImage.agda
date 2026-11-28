{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeBranchWordImage where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; idEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.Relation.Nullary using (Dec)
import GenerativeObservationRouting as R
import GenerativeSequenceRouting as C
import GenerativeSequenceBranchWords as Methods
import GenerativeObservationSequence as Q
import GenerativeSequenceRun
import GenerativeTelescope as G
import GenerativeBranchArchive as A
import GenerativeBranchRouting as Branch
import GenerativeBranchWords
import GenerativeBranchWordsExecution

module Wire = GenerativeBranchWords.Protocol Methods.names using (send; Accepted; accept; from-source)
private module Run = GenerativeBranchWordsExecution.Protocol.Model.Installed Methods.names Bool Unit (λ k _ → R.Answer k) R.table using (receive; sound)
private module Seq = GenerativeSequenceRun.Model R.Method Bool Unit (λ k _ → R.Answer k)
open Branch using (module P; module Checkpoint)

-- Source ABI for the native selector subset. Each scoped name or ticket
-- selector has canonical operand word 21+j followed by the list end 6.
words : List ℕ
words = 2 ∷ 5 ∷ 24 ∷ 6 ∷ 23 ∷ 6 ∷
  4 ∷ 7 ∷ 6 ∷ 5 ∷ 25 ∷ 6 ∷ 21 ∷ 6 ∷
  3 ∷ 5 ∷ 23 ∷ 6 ∷ 22 ∷ 6 ∷
  1 ∷ 5 ∷ 25 ∷ 6 ∷ 24 ∷ 6 ∷
  2 ∷ 5 ∷ 22 ∷ 6 ∷ 21 ∷ 6 ∷
  3 ∷ 5 ∷ 23 ∷ 6 ∷ 21 ∷ 6 ∷ []

authored : List ℕ
authored = Wire.send (A.archive Branch.source)

written : authored ≡ words
written = refl

check : Dec (Wire.Accepted R.cut words)
check = Wire.accept C.valid words

known : Wire.Accepted R.cut words
known = Wire.from-source C.valid Branch.source

data Status : Type where done asking inspecting : Status

status : ∀ {c} → Branch.Run.Resident c → Status
status (P.ret _) = done
status (P.call (R.M.request _) _) = asking
status (P.call (R.M.read _ _) _) = inspecting

private
  home = Checkpoint.after 2 Branch.program
  left-space : P.Play (snd (home (Branch.prefix false))) ≃ Bool
  left-space = isoToEquiv (iso (λ r → r .fst .snd) (λ b → (tt , b) , tt*)
    (λ _ → refl) (λ { ((tt , _) , tt*) → refl }))
  right-space : P.Play (snd (home (Branch.prefix true))) ≃ Unit
  right-space = isoToEquiv (iso (λ _ → tt) (λ _ → tt*) (λ _ → refl) (λ _ → refl))

module Vat (ok : Wire.Accepted R.cut words) where
  resident = Run.receive ok (R.ρ , R.origin) false
  line = Run.sound C.valid Branch.source ok (R.ρ , R.origin) false

  parked : Bool → Checkpoint.Trace 2 resident
  parked b = transport (λ i → Checkpoint.Trace 2 (line i)) (Branch.prefix b)
  residual = Checkpoint.after 2 resident

  private
    track : (b : Bool) → home (Branch.prefix b) ≡ residual (parked b)
    track b i = Checkpoint.after 2 (line i)
      (transport-filler (λ j → Checkpoint.Trace 2 (line j)) (Branch.prefix b) i)
    tails : (b : Bool) → P.Play (snd (residual (parked b))) ≃ P.Play (snd (home (Branch.prefix b)))
    tails b = invEquiv (pathToEquiv (λ i → P.Play (snd (track b i))))

  same-cut : fst (residual (parked true)) ≡ fst (residual (parked false))
  same-cut = sym (cong fst (track true)) ∙ cong fst (track false)

  already-returned : status (snd (residual (parked true))) ≡ done
  already-returned = sym (cong (λ z → status (snd z)) (track true))

  awaits-ordinary : status (snd (residual (parked false))) ≡ asking
  awaits-ordinary = sym (cong (λ z → status (snd z)) (track false))

  complete-future : P.Play (snd (residual (parked true))) ≃ Unit
  complete-future = tails true ∙ₑ right-space
  independent-reply : P.Play (snd (residual (parked false))) ≃ Bool
  independent-reply = tails false ∙ₑ left-space

  different-depths : Branch.Count.Uniform resident → ⊥
  different-depths u = Branch.varies (subst Branch.Count.Uniform (sym line) u)

  outside-spine : ∀ {Γ} {s : G.Tel Γ} (src : Q.Source R.Method s) (e : Seq.Environment s) →
    Seq.Installed.run R.table src e false ≡ resident → ⊥
  outside-spine src e eq = Branch.outside-spine src e (eq ∙ sym line)
