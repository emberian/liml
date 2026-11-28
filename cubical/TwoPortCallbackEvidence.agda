{-# OPTIONS --cubical --safe --guardedness #-}
module TwoPortCallbackEvidence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; idEquiv)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; rCancel; assoc)
open import Cubical.Foundations.Transport using (transportComposite)
open import Cubical.Foundations.Univalence using (ua; uaβ)
open import Cubical.Data.Bool using (Bool; false; true; not; notEquiv; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.List.Base using ([]; _∷_; _++_)
open import Cubical.Data.Nat.Base using (ℕ)
import ConversionFrameFlight as Flight
import ConversionFrameFlightAdmission as Words
import GenerativeNativeHandoffClock as Native
import TicketCompilation as Encoded
import TwoPort as Port
import TwoPortTicketDescent as Descent

private
  turn : (b : Bool) (w : Flight.Word) → Flight.port b (true ∷ w) ≡ Flight.port (not b) w
  turn b w with b | Flight.odd w
  ... | true  | false = refl
  ... | false | false = refl
  ... | true  | true  = refl
  ... | false | true  = refl

  append : (b : Bool) (u v : Flight.Word) → Flight.port b (u ++ v) ≡ Flight.port (Flight.port b u) v
  append false [] v = refl
  append true [] v = refl
  append b (false ∷ u) v = append b u v
  append b (true ∷ u) v = turn b (u ++ v) ∙ append (not b) u v ∙ cong (λ x → Flight.port x v) (sym (turn b u))

-- A screenshot's global evidence carrier and all its local reading
-- types can be H everywhere. A chosen chart comparison still changes
-- a returned witness. H may have paths in arbitrarily high dimensions.
module Reading {ℓ} (H : Type ℓ) (choice : H ≃ H) where
  module W = Descent.Wire (λ _ → H)

  chart : Bool → H ≡ H
  chart false = refl
  chart true  = ua choice

  global : W.Extension
  global = (λ _ → H) , λ n b → chart b

  private
    change : Bool → Bool → H → H
    change a b = transport (sym (chart a) ∙ chart b)

    telescope : (a b c : Bool) (h : H) → change b c (change a b h) ≡ change a c h
    telescope a b c h = sym (transportComposite (A ∙ B) (sym B ∙ C) h) ∙ cong (λ q → transport q h) cancel
      where
      A = sym (chart a)
      B = chart b
      C = chart c
      cancel : (A ∙ B) ∙ (sym B ∙ C) ≡ A ∙ C
      cancel = sym (assoc A B (sym B ∙ C)) ∙ cong (A ∙_)
        (assoc B (sym B) C ∙ cong (_∙ C) (rCancel B) ∙ sym (lUnit C))

    simplify : (s t : H ≡ H) → refl ∙ sym s ∙ refl ∙ t ∙ refl ≡ sym s ∙ t
    simplify s t = sym (lUnit _) ∙ cong (sym s ∙_) (sym (lUnit _) ∙ sym (rUnit t))

  module Run (route : Flight.Word) (sent arriving : ℕ) where
    private
      p = Flight.physical route
      b = snd (Words.decode arriving)
      n = fst (Words.decode arriving)
      low = λ (t : Encoded.Ticket Port.standard) → snd (lower t)
      lands : low (subst Encoded.Ticket (sym p) (Native.decode arriving)) ≡ Flight.port b route
      lands = cong low (Encoded.carry (sym p) n b) ∙ Flight.incoming route b

    module Callback = W.Resume global sent arriving (Flight.physical route)

    returned-port : snd (Words.decode (Native.Run.output route sent arriving)) ≡ Flight.port b route
    returned-port = cong (λ z → snd (Words.decode z)) (Native.Run.output-law route sent arriving
      ∙ cong (Native.move route) (sym (Words.pack-decode arriving)) ∙ Native.move-pack route n b)
      ∙ cong snd (Words.decode-pack (n , Flight.port b route))

    -- The exact action for every arrival and every finite word is the
    -- change from the incoming chart to the chart observed on return.
    reads : (h : H) → fst Callback.carried h ≡ transport (sym (chart b) ∙ chart (Flight.port b route)) h
    reads h = cong (λ q → transport q h)
      (simplify (chart b) _ ∙ cong (sym (chart b) ∙_) (cong chart lands))

    -- On a turn from even to odd, the chosen automorphism *computes*
    -- the observable returned proof object, at any outgoing warrant.
    even-to-odd : b ≡ false → Flight.port false route ≡ true →
      (h : H) → fst Callback.carried h ≡ fst choice h
    even-to-odd even odd h = reads h
      ∙ cong (λ v → transport (sym (chart v) ∙ chart (Flight.port v route)) h) even
      ∙ cong (λ v → transport (refl ∙ chart v) h) odd
      ∙ cong (λ q → transport q h) (sym (lUnit (ua choice))) ∙ uaβ choice h

  -- Feed the actual first callback result to another restored screenshot.
  -- Its independently issued warrant may differ from both other warrants.
  -- At any proof dimension the middle chart cancels on returned evidence.
  module Itinerary (u v : Flight.Word) (s₁ s₂ s₃ arriving : ℕ) where
    module First  = Run u s₁ arriving
    module Second = Run v s₂ (Native.Run.output u s₁ arriving)
    module Whole  = Run (u ++ v) s₃ arriving

    composes : (h : H) → fst Second.Callback.carried (fst First.Callback.carried h) ≡ fst Whole.Callback.carried h
    composes h = cong (fst Second.Callback.carried) (First.reads h)
      ∙ Second.reads (change b c h) ∙ cong (λ k → change k (Flight.port k v) (change b c h)) First.returned-port
      ∙ telescope b c (Flight.port c v) h ∙ cong (λ k → change b k h) (sym (append b u v)) ∙ sym (Whole.reads h)
      where
      b = snd (Words.decode arriving)
      c = Flight.port b u

-- Same authored callback, receipt, reply, clock, and local evidence
-- types. Evaluating the independently chosen passport distinguishes
-- the returned Boolean witness at the *same numerical* callback value.
module Separates (sent : ℕ) where
  private
    word = true ∷ []
    module Keep = Reading.Run Bool (idEquiv Bool) word sent 0
    module Toggle = Reading.Run Bool notEquiv word sent 0

  observable : fst Keep.Callback.carried false ≡ fst Toggle.Callback.carried false → ⊥
  observable same = false≢true (sym (Keep.even-to-odd refl refl false)
    ∙ same ∙ Toggle.even-to-odd refl refl false)
