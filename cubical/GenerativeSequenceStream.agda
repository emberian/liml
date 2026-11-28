{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSequenceStream where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Maybe using (Maybe; just; nothing; just-inj)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit; tt)
import GenerativeObservationSource as O
import GenerativeObservationSequence as Q

Words = List ℕ
Operand = Words × Words
Route = O.Instructions ℕ Operand

record Frame : Type where
  constructor ask
  field
    head : Operand
    after : Route

Script = Q.Steps (λ (_ : Unit) → tt) (λ _ → Frame) tt

-- Prefix grammar for the outer protocol. 0/1 close or extend the spine,
-- 2 starts a frame, 3/4 return or inspect, 5 pairs operand streams,
-- 6 ends an embedded stream, and 7+n prepends n to that stream.
private
  pattern datum n = suc (suc (suc (suc (suc (suc (suc n))))))

  putWords : Words → Words → Words
  putWords [] rest = 6 ∷ rest
  putWords (x ∷ xs) rest = datum x ∷ putWords xs rest

  putInput : Operand → Words → Words
  putInput (k , u) rest = 5 ∷ putWords k (putWords u rest)

  putRoute : Route → Words → Words
  putRoute (O.send p) rest = 3 ∷ putInput p rest
  putRoute (O.inspect a p y n) rest = 4 ∷ putWords (a ∷ []) (putInput p (putRoute y (putRoute n rest)))

  putFrame : Frame → Words → Words
  putFrame (ask p r) rest = 2 ∷ putInput p (putRoute r rest)

  put : Script → Words → Words
  put (Q.finish f) rest = 0 ∷ putFrame f rest
  put (Q.followed f t) rest = 1 ∷ putFrame f (put t rest)

  data Piece : Type where
    words : Words → Piece
    input : Operand → Piece
    route : Route → Piece
    frame : Frame → Piece
    script : Script → Piece

  Stack = List Piece

  apply : ℕ → Stack → Maybe Stack
  apply 0 (frame f ∷ s) = just (script (Q.finish f) ∷ s)
  apply 1 (frame f ∷ script t ∷ s) = just (script (Q.followed f t) ∷ s)
  apply 2 (input p ∷ route r ∷ s) = just (frame (ask p r) ∷ s)
  apply 3 (input p ∷ s) = just (route (O.send p) ∷ s)
  apply 4 (words (a ∷ []) ∷ input p ∷ route y ∷ route n ∷ s) =
    just (route (O.inspect a p y n) ∷ s)
  apply 5 (words k ∷ words t ∷ s) = just (input (k , t) ∷ s)
  apply 6 s = just (words [] ∷ s)
  apply (datum n) (words xs ∷ s) = just (words (n ∷ xs) ∷ s)
  apply _ _ = nothing

  step : ℕ → Maybe Stack → Maybe Stack
  step w (just s) = apply w s
  step _ nothing = nothing

  scan : Words → Maybe Stack
  scan [] = just []
  scan (w ∷ ws) = step w (scan ws)

  only : Maybe Stack → Maybe Script
  only (just (script t ∷ [])) = just t
  only _ = nothing

  Pushes : (Words → Words) → Piece → Type
  Pushes f piece = ∀ {ws s} → scan ws ≡ just s → scan (f ws) ≡ just (piece ∷ s)

  local : (xs : Words) → Pushes (putWords xs) (words xs)
  local [] h = cong (step 6) h
  local (n ∷ xs) h = cong (step (datum n)) (local xs h)

  pair : (p : Operand) → Pushes (putInput p) (input p)
  pair (k , t) h = cong (step 5) (local k (local t h))

  method : (r : Route) → Pushes (putRoute r) (route r)
  method (O.send p) h = cong (step 3) (pair p h)
  method (O.inspect a p y n) {ws} {s} h = cong (step 4)
    (local (a ∷ []) {ws = putInput p (putRoute y (putRoute n ws))}
      (pair p {ws = putRoute y (putRoute n ws)} (method y {ws = putRoute n ws} (method n {ws = ws} h))))

  first : (f : Frame) → Pushes (putFrame f) (frame f)
  first (ask p r) h = cong (step 2) (pair p (method r h))

  spine : (t : Script) → Pushes (put t) (script t)
  spine (Q.finish f) h = cong (step 0) (first f h)
  spine (Q.followed f t) h = cong (step 1) (first f (spine t h))

encode : Script → Words
encode t = put t []

decode : Words → Maybe Script
decode ws = only (scan ws)

round : (t : Script) → decode (encode t) ≡ just t
round t = cong only (spine t {ws = []} {s = []} refl)

injective : {r t : Script} → encode r ≡ encode t → r ≡ t
injective {r} {t} p = just-inj r t (sym (round r) ∙ cong decode p ∙ round t)
