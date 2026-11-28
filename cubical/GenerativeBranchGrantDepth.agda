{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeBranchGrantDepth where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import GenerativeObservationRouting as R
import GenerativeObservationGrantGrowth as Grant
import GenerativeObservationPermission as Permits
import GenerativeSequenceRouting as Saved
import GenerativeBranchSource as B
import GenerativeBranchRun
import GenerativeBranchRouting as Example
import GenerativeBranchDepth as Depth

private
  Answers = λ (k : Bool) (_ : Unit) → R.Answer k
  table = Permits.install R.Method Bool Unit Answers Grant.installed
  module Run = GenerativeBranchRun.Model.Installed R.Method Bool Unit Answers table using (run; route; module P)
  module Count = Depth.Model.Installed R.Method Bool Unit Answers table using (calls)
  module P = Run.P

program = Run.run Example.source (R.ρ , R.origin) false
-- Both replies have exactly the same token and Boolean warrant. The
-- newly added read grant alone selects a further ordinary demand.
original : P.Play program
original = (tt , true) , inl tt , tt*

added : Bool → P.Play program
added b = (tt , true) , inr tt , (tt , b) , tt*

original-depth : Count.calls program original ≡ 1
original-depth = refl

added-depth : (b : Bool) → Count.calls program (added b) ≡ 2
added-depth b = refl

pending = Run.route R.request
  (B.inspect R.read-bit R.incoming (B.finish R.onward)
    (B.follow R.back (B.demand Saved.selected (B.finish Saved.latest))))
  (R.ρ , R.origin) tt true false

Stops = (r : P.Play pending) → Count.calls pending r ≡ 0
OldStops = (g : Unit) (tail : P.Play (P.ret {A = λ _ → R.M.Paid} {x = false} (true , tt , tt))) →
  Count.calls pending (inl g , tail) ≡ 0

saved-stop : OldStops
saved-stop tt _ = refl

-- The added permit admits a real complete execution with another
-- ordinary call. It refutes every possible extension of saved-stop.
no-new-stop : Stops → ⊥
no-new-stop all = snotz (all (inr tt , (tt , false) , tt*))

SameWorld = (r : P.Play pending) → P.end pending r ≡ false
OldWorld = (g : Unit) (tail : P.Play (P.ret {A = λ _ → R.M.Paid} {x = false} (true , tt , tt))) →
  P.end pending (inl g , tail) ≡ false

restrict : SameWorld → OldWorld
restrict all g t = all (inl g , t)

saved-world : OldWorld
saved-world g t = refl

-- The same pushout of grants preserves this different predicate. Its
-- new branch still ends at the old cut for each independently paid reply.
world-survives : fiber restrict saved-world
world-survives = all , refl
  where
  all : SameWorld
  all (inl tt , t) = refl
  all (inr tt , (tt , b) , t) = refl
  all (push () i , t)
