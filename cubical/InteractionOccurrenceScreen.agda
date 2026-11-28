{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionOccurrenceScreen where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; true; false; not)
open import Cubical.Data.Bool.Properties using (true≢false; false≢true)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Relation.Nullary.Base using (¬_)

data Event : Type where
  tap inspect : Event

record State : Type where
  constructor panel
  field latch screen : Bool
open State public

-- Tapping toggles an internal latch. The screen updates only on inspection.
step : State → Event → State
step s tap = panel (not (latch s)) (screen s)
step s inspect = panel (latch s) (latch s)

run : State → List Event → State
run s [] = s
run s (e ∷ es) = run (step s e) es

-- Every individual event passes the one-versus-two screen comparison
-- from every state, even an arbitrary state reached by an earlier prefix.
immediate : (s : State) (e : Event) →
  screen (step s e) ≡ screen (step (step s e) e)
immediate s tap = refl
immediate s inspect = refl

-- The same continuation distinguishes a repeated tap from a single tap
-- at every starting state, regardless of the previous screen contents.
inspect-separates : (s : State) →
  ¬ (screen (run s (tap ∷ inspect ∷ [])) ≡ screen (run s (tap ∷ tap ∷ inspect ∷ [])))
inspect-separates (panel false _) = true≢false
inspect-separates (panel true _) = false≢true
