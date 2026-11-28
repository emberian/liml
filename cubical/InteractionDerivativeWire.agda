{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionDerivativeWire where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (rUnit)
import ResidentProtocol as RP
open RP.Signature
import InteractionMachine as I
open I.Live
open I.Wire
import InteractionDerivative as D
open D.Edits
open D.View

-- Commands publish the current observation. A reply is an edit anchored
-- at the actual writable state. This interface also supports observers
-- whose own private future behavior changes after equal visible frames.
port : ∀ {ℓ} → D.Edits ℓ ℓ → Type ℓ → RP.Signature ℓ ℓ ℓ
World (port E O) = State E
Command (port E O) _ = O
Answer (port E O) x _ = Delta E x
next (port E O) x _ u = apply E x u

observe : ∀ {ℓ} {O : Type ℓ} (E : D.Edits ℓ ℓ) → (State E → O) →
  (x : State E) → I.Live (port E O) x
offer (observe E read x) = read x
react (observe E read x) u = observe E read (apply E x u)

module Through {ℓ} {A B : D.Edits ℓ ℓ} (F : D.View A B) {O : Type ℓ} where
  -- A resident can be one identification away from the source view.
  -- Deliver its delta into the stored fiber before advancing any cut.
  route-edit : ∀ {x y} → y ≡ render F x → Delta A x → Delta B y
  route-edit {x} p u = subst (Delta B) (sym p) (derive F x u)

  advances : ∀ {x y} (p : y ≡ render F x) (u : Delta A x) →
    apply B y (route-edit p u) ≡ render F (apply A x u)
  advances {x} p u =
    (λ i → apply B (p i) (transport-filler (λ j → Delta B (p (~ j))) (derive F x u) (~ i)))
      ∙ exact F x u

  resident : ∀ {x y} → y ≡ render F x → I.Wire (port B O) (port A O) y x
  publish (resident p) o = o
  route (resident p) o u = route-edit p u
  rewire (resident p) o u = resident (advances p u)

  -- A composed live UI now reacts at every finite or infinite depth.
  -- The endpoint path is carried in the residual wire, so the next
  -- patch is routed into exactly the display at which it is received.
  correct : (read : State B → O) {x : State A} {y : State B} (p : y ≡ render F x) →
    I.attach (resident p) (observe B read y) ≡ observe A (λ a → read (render F a)) x
  offer (correct read p i) = read (p i)
  react (correct read p i) u = correct read (advances p u) i

  first : (x : State A) (o : O) (u : Delta A x) →
    route (resident {x = x} refl) o u ≡ derive F x u
  first x o u = substRefl {B = Delta B} (derive F x u)

  -- Works for any stateful inner resident. The capture records exactly
  -- the routed events up to this outer cut and the particular residual
  -- wire needed to operate the rest of the display from that cut.
  module Cut {x y} (p : y ≡ render F x) (display : I.Live (port B O) y) where
    private
      module Inner = I.Cuts {S = port B O}
      module Outer = I.Cuts {S = port A O}
    module Entry = I.Through {S = port B O} {T = port A O}

    save : (prefix : Outer.Prefix (I.attach (resident p) display)) →
      Entry.Capture (resident p) display prefix
    save = Entry.capture (resident p) display
