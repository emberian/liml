{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedTicketReadback where

open import Cubical.Foundations.Prelude hiding (empty; comp; Sub)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import ReflectedTicketNaturality
import ReflectedRelationBase as B
import ReflectedRelations

module For {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) (n : Level) where
  module O = B.Over Atom Edge
  module N = ReflectedTicketNaturality.For Atom Edge
  module I = ReflectedRelations.Interpret Atom Edge
  open O.S

  m = ℓ-max ℓ n

  -- Interpret worlds by syntax. Lifting the syntax accommodates a clock
  -- with large ticket fibers even when its ports and edges are small.
  syntaxClock : O.Ground m
  syntaxClock = record
    { World = Lift {j = n} (Key empty)
    ; Ticket = λ _ → Unit*
    ; policy = λ x y → lift (gate (lower x) (lower y))
    ; point = λ a → lift (atom a)
    ; edge = λ a b e i → lift (equate a b e i)
    }

  module Free = N.At syntaxClock
  open Free using (Resident)

  -- Evaluation here produces a path in the generated key syntax. It
  -- uses the same interpreter as ordinary execution.
  readback : ∀ {a b} → Resident a b → atom {empty} a ≡ atom b
  readback t = cong lower (Free.route t)

  reify : ∀ {a b} → Resident a b → Resident a b
  reify t = Free.along (readback t)

  module AtGround (K : O.Ground m) where
    module T = N.At K
    module S = O.Sem K
    open O.Ground K using (World; Ticket; point; policy)

    read : Key empty → World
    read q = S.val-key q tt*

    module Input {a : Atom} (u : Ticket (point a)) where
      probe = Free.withTickets (Free.From a)

      -- The graph reads an arbitrary source key using the chosen target
      -- interpreter. Each path-valued ticket reads as transport of u.
      graph : O.GroundRel probe K m
      graph = record
        { WorldR = λ q y → read (lower q) ≡ y
        ; TicketR = λ {q} h p v →
            PathP (λ i → Ticket (h i))
                  (subst Ticket (cong (λ x → read (lower x)) p) u) v
        ; policyR = λ p q i → policy (p i) (q i)
        ; pointR = λ _ → refl
        ; edgeR = λ _ _ _ _ → refl
        }
      module Related = I.For probe K graph

      faithful : ∀ {b} (t : Resident a b)
        → subst Ticket (cong read (readback t)) u ≡ S.val t tt* u
      faithful t = Related.Val t tt* tt* tt* refl u (substRefl {B = Ticket} u)

  module Target (K : O.Ground m) where
    module T = N.At K
    open O.Ground K using (point; Ticket)

    -- Reification returns an executable source term with the same action
    -- as the starting term in every target interpreter.
    sound : ∀ {a b} (t : Resident a b) (u : Ticket (point a))
      → T.run (reify t) Ticket u ≡ T.run t Ticket u
    sound {a} t u = T.along-action Ticket u (readback t) ∙ Input.faithful t
      where module Input = AtGround.Input K {a} u

    equal-actions : ∀ {a b} (t s : Resident a b) → readback t ≡ readback s
      → (u : Ticket (point a)) → T.run t Ticket u ≡ T.run s Ticket u
    equal-actions {a} t s h u = sym (Input.faithful t)
      ∙ cong (λ p → subst Ticket (cong (AtGround.read K) p) u) h
      ∙ Input.faithful s
      where module Input = AtGround.Input K {a} u

  complete : ∀ {a b} (t s : Resident a b)
    → ((K : O.Ground m) (u : O.Ground.Ticket K (O.Ground.point K a))
        → O.Sem.val K t tt* u ≡ O.Sem.val K s tt* u)
    → readback t ≡ readback s
  complete {a} t s agrees = cong (cong lower) (agrees (Free.withTickets (Free.From a)) refl)

  readback-stable : ∀ {a b} (t : Resident a b) → readback (reify t) ≡ readback t
  readback-stable t = complete (reify t) t (λ K → Target.sound K t)

  reify-idempotent : ∀ {a b} (t : Resident a b) → reify (reify t) ≡ reify t
  reify-idempotent t = cong Free.along (readback-stable t)
