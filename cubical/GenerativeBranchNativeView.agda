{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeBranchNativeView where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
import GenerativeBranchWordImage as Word
import GenerativeBranchRouting as C
import GenerativeBranchRun
import GenerativeObservationRouting as R

-- gd_observe of the finite selector worker represents each offered
-- subject as [status,physical-cut,key,raw-ticket,warrant]. A unit
-- warrant and the unit token both have the representation zero.
bit : Bool → ℕ
bit false = 0
bit true = 1
warrant : (k : Bool) → R.Answer k → ℕ
warrant false = bit
warrant true = λ _ → 0

head : ℕ → Bool → R.M.Paid → List ℕ
head tag c (k , _ , w) = tag ∷ bit c ∷ bit k ∷ 0 ∷ warrant k w ∷ []

header : (z : Σ Bool C.Run.Resident) → List ℕ
header (c , C.P.ret p) = head 8 c p
header (c , C.P.call (R.M.request p) _) = head 6 c p
header (c , C.P.call (R.M.read _ p) _) = head 7 c p

-- Compare the finite HOL/CakeML experiment at every event boundary.
-- These events are source replies/admitted permits rather than guesses
-- reconstructed from the output tag. A receiver can choose its own typing.
module Vat (ok : Word.Wire.Accepted R.cut Word.words) where
  private module V = Word.Vat ok
  private module H = C.Checkpoint

  report : (n : ℕ) → H.Trace n V.resident → List ℕ
  report n t = header (H.after n V.resident t)
  carry : (n : ℕ) → H.Trace n C.program → H.Trace n V.resident
  carry n t = transport (λ i → H.Trace n (V.line i)) t

  agrees : (n : ℕ) (t : H.Trace n C.program) → report n (carry n t) ≡ header (H.after n C.program t)
  agrees n t i = header (H.after n (V.line (~ i)) (transport-filler (λ j → H.Trace n (V.line j)) t (~ i)))

  offered : report 0 (carry 0 tt*) ≡ 6 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []
  offered = agrees 0 tt*

  read : (b : Bool) → report 1 (carry 1 ((tt , b) , tt*)) ≡ 7 ∷ 0 ∷ 0 ∷ 0 ∷ bit b ∷ []
  read false = agrees 1 ((tt , false) , tt*)
  read true = agrees 1 ((tt , true) , tt*)

  direct : report 2 (carry 2 (C.prefix true)) ≡ 8 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ []
  direct = agrees 2 (C.prefix true)
  pending : report 2 (carry 2 (C.prefix false)) ≡ 6 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []
  pending = agrees 2 (C.prefix false)

  second : (b : Bool) → report 3 (carry 3 ((tt , false) , tt , (tt , b) , tt*)) ≡
    8 ∷ 0 ∷ 0 ∷ 0 ∷ bit b ∷ []
  second false = agrees 3 ((tt , false) , tt , (tt , false) , tt*)
  second true = agrees 3 ((tt , false) , tt , (tt , true) , tt*)

-- With just the positive read-bit row, the identical source still admits
-- the right path. Completing the left one would require an inhabitant
-- of the revoked authority. The physical offer itself remains observable.
only-true : R.M.Installation
R.M.Installation.CanRead only-true false _ false _ false = ⊥
R.M.Installation.CanRead only-true false _ false _ true = Unit
R.M.Installation.CanRead only-true false _ true _ _ = ⊥
R.M.Installation.CanRead only-true true _ _ _ _ = ⊥
R.M.Installation.observe only-true _ _ false _ h _ = h
R.M.Installation.observe only-true _ _ true _ _ _ = false

private module Denied = GenerativeBranchRun.Model.Installed R.Method Bool Unit (λ k _ → R.Answer k) only-true
partial = Denied.run C.source (R.ρ , R.origin) false
open-true : Denied.P.Play partial
open-true = (tt , true) , tt , tt*
no-false-permit : (r : Denied.P.Play partial) → snd (fst r) ≡ false → ⊥
no-false-permit ((tt , false) , deny , _) eq = deny
no-false-permit ((tt , true) , _) eq = false≢true (sym eq)
  where open import Cubical.Data.Bool using (false≢true)
