{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionOccurrenceScreen where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; true; false; not; _≟_)
open import Cubical.Data.Bool.Properties using (true≢false; false≢true)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Relation.Nullary using (¬_; Discrete; yes; no)
import InteractionOccurrence

data Event : Type where
  tap inspect : Event

tag : Event → Bool
tag tap = true
tag inspect = false

decide : Discrete Event
decide tap tap = yes refl
decide inspect inspect = yes refl
decide tap inspect = no (λ p → true≢false (cong tag p))
decide inspect tap = no (λ p → false≢true (cong tag p))

record State : Type where
  constructor panel
  field latch screen : Bool
open State public

-- Tapping toggles an internal latch. The screen updates only on inspection.
step : State → Event → State
step s tap = panel (not (latch s)) (screen s)
step s inspect = panel (latch s) (latch s)

module Panel = InteractionOccurrence.For Event decide State step Bool screen
open Panel using (run) public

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


unsafe : ∀ s → ¬ Panel.Sound s
unsafe s h = inspect-separates s (h (tap ∷ tap ∷ inspect ∷ []))

cannot-lower : ∀ s → ¬ Panel.ResidualIdempotent s
cannot-lower s h = unsafe s (Panel.lower s h)

-- The general analysis actually returns the skipped tap and the inspection
-- that revealed it, even though the failed input was given as a single log.
diagnosis : ∀ s → Panel.Loss s
diagnosis s = Panel.diagnose _≟_ s (tap ∷ tap ∷ inspect ∷ []) (inspect-separates s)

found : ∀ s → Panel.Loss.following (diagnosis s) ≡ inspect ∷ []
found (panel false _) = refl
found (panel true _) = refl

-- Holding the last accepted value is safe under any sequence of occurrences
-- from any initial reading. Its repeated receipt gives a path of whole states.
module Hold {e} {E : Type e} (decide : Discrete E) where
  module H = InteractionOccurrence.Exact E decide E (λ old new → new)

  safe : ∀ initial → H.M.Sound initial
  safe initial = H.from-cut initial (λ _ _ → refl)
