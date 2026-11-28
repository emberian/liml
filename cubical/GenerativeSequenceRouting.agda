{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSequenceRouting where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; true; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeObservationSource as O
import GenerativeObservationSequence as Q
import GenerativeObservationRouting as R
import GenerativeSequenceRun
import GenerativeSequenceReceipt as Archive

open R using (Method; cut; Answer; frame; ρ; origin)
module Run = GenerativeSequenceRun.Model.Installed Method Bool Unit (λ k _ → Answer k) R.table
module P = Run.P

selected : O.Operand (Q.output cut)
selected = O.pay (L.var (L.vs L.vz)) (L.var L.vz) (G.var (L.vs L.vz)) (G.var L.vz)

latest : O.Operand (G.snoc (Q.output cut) (G.reply (O.Operand.key selected)))
latest = O.pay (L.var (L.vs (L.vs L.vz))) (L.var L.vz) (G.var (L.vs (L.vs L.vz))) (G.var L.vz)

source : Q.Source Method cut
source = Q.followed frame (Q.finish (O.ask selected (O.send latest)))

wire : Archive.Wire Method R.Γ
wire = Archive.archive source

valid : G.Valid cut
valid = G.snocV (G.snocV (G.snocV (G.snocV G.rootV G.nameF) (G.replyF (G.var L.vz))) G.nameF)
  (G.replyF (G.var L.vz))

admitted : Archive.Receipt cut wire
admitted = Archive.complete valid source

-- At the intermediate physical world false, the second head is chosen
-- by the first answer's *warrant*. Its new answer has type Bool or Unit.
program = Run.run source (ρ , origin) false

left-play : Bool → P.Play program
left-play b = (tt , false) , tt , (tt , b) , tt*

right-play : Unit → P.Play program
right-play u = (tt , true) , tt , (tt , u) , tt*

left-out : (b : Bool) → Run.observation program (left-play b) ≡ (false , false , tt , b)
left-out false = refl
left-out true = refl

right-out : (u : Unit) → Run.observation program (right-play u) ≡ (true , true , tt , u)
right-out tt = refl

-- Equal final cuts do not determine equal callback results. Even after
-- the first request and authorized read have run, either new reply is live.
independent : P.value program (left-play false) ≡ P.value program (left-play true) → ⊥
independent p = false≢true (cong read p)
  where
  read : R.M.Paid → Bool
  read (false , _ , b) = b
  read (true , _ , _) = false
