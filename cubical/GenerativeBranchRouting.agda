{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeBranchRouting where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
import GenerativeTelescope as G
import GenerativeObservationRouting as R
import GenerativeObservationSequence as Q
import GenerativeSequenceRouting as C
import GenerativeSequenceRun
import GenerativeBranchSource as B
import GenerativeBranchRun
import GenerativeBranchDepth
import HandlerFrontier

module Sem = GenerativeBranchRun.Model R.Method Bool Unit (λ k _ → R.Answer k)
module Run = Sem.Installed R.table
module P = Run.P
module Count = GenerativeBranchDepth.Model.Installed R.Method Bool Unit (λ k _ → R.Answer k) R.table
private module Seq = GenerativeSequenceRun.Model R.Method Bool Unit (λ k _ → R.Answer k)
private module Old = Seq.Installed R.table using (run)
module Checkpoint = HandlerFrontier.Checkpoints R.Live.sig using (Trace; after)

-- The true branch ends this computation. Only the false branch ships a
-- fresh ordinary request. That request inherits the selected destination
-- and its paid ticket in two new lexical bindings.
source : B.Block R.Method R.cut
source = B.demand R.request (B.inspect R.read-bit R.incoming (B.finish R.onward)
  (B.follow R.back (B.demand C.selected (B.finish C.latest))))

program = Run.run source (R.ρ , R.origin) false

direct : P.Play program
direct = (tt , true) , tt , tt*

later : Bool → P.Play program
later b = (tt , false) , tt , (tt , b) , tt*

direct-result : Path (Σ Bool (λ _ → R.M.Paid)) (P.end program direct , P.value program direct) (false , true , tt , tt)
direct-result = refl

later-result : (b : Bool) → Path (Σ Bool (λ _ → R.M.Paid)) (P.end program (later b) , P.value program (later b))
  (false , false , tt , b)
later-result false = refl
later-result true = refl

one : Count.calls program direct ≡ 1
one = refl

two : (b : Bool) → Count.calls program (later b) ≡ 2
two _ = refl

at-least-two : ℕ → Bool
at-least-two zero = false
at-least-two (suc zero) = false
at-least-two (suc (suc _)) = true

varies : Count.Uniform program → ⊥
varies u = false≢true (cong at-least-two (u direct (later false)))

-- This separates the languages at the level of open machines, even if
-- another author chooses completely different code, telescope or warrants.
outside-spine : ∀ {Γ} {s : G.Tel Γ} (src : Q.Source R.Method s) (e : Seq.Environment s) →
  Old.run src e false ≡ program → ⊥
outside-spine src e eq = varies (subst Count.Uniform eq (Count.uniform src e false))

prefix : Bool → Checkpoint.Trace 2 program
prefix b = (tt , b) , tt , tt*

raw-stop :
  fst (Checkpoint.after 2 program (prefix false)) ≡ fst (Checkpoint.after 2 program (prefix true))
raw-stop = refl
