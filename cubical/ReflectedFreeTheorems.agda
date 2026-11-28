{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedFreeTheorems where

open import Cubical.Foundations.Prelude hiding (empty; comp; Sub)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import ReflectedRelationBase as B
import ReflectedRelations

module For {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module O = B.Over Atom Edge
  module I = ReflectedRelations.Interpret Atom Edge
  open O.S

  -- A ground gives the resident no instruction for inspecting an opaque
  -- ticket. This relation forgets even the addresses of its two operands.
  indiscrete : ∀ {m} (L R : O.Ground m) → O.GroundRel L R m
  indiscrete L R = record
    { WorldR = λ _ _ → Unit*
    ; TicketR = λ _ _ _ → Unit*
    ; policyR = λ _ _ → tt*
    ; pointR = λ _ → tt*
    ; edgeR = λ _ _ _ _ → tt*
    }

  -- Quantification is over every generated term, including terms using
  -- identity elimination, contextual code and the equational constructors.
  -- The two fibers may differ in size, clock action, and world type.
  observes-no-ticket : ∀ {m} (L R : O.Ground m) (q : Key empty)
    (p : Tm empty (piT (reply q) (bool _)))
    (u : O.Ground.Ticket L (O.Sem.val-key L q tt*))
    (v : O.Ground.Ticket R (O.Sem.val-key R q tt*))
    → O.Sem.val L p tt* u ≡ O.Sem.val R p tt* v
  observes-no-ticket L R q p u v = cong lift (B.sameBit (lower
    (J.Val p tt* tt* tt* u v tt*)))
    where module J = I.For L R (indiscrete L R)

  constantTickets : ∀ {m} → O.Ground m → Type m → O.Ground m
  constantTickets G A = record G { Ticket = λ _ → A }

  module Identity {m} (G : O.Ground m) (A : Type m) (a : A) where
    probe = constantTickets G Unit*
    target = constantTickets G A

    -- The graph of the chosen point from a one-element source.
    atPoint : O.GroundRel probe target m
    atPoint = record
      { WorldR = λ _ _ → Unit*
      ; TicketR = λ _ _ x → a ≡ x
      ; policyR = λ _ _ → tt*
      ; pointR = λ _ → tt*
      ; edgeR = λ _ _ _ _ → tt*
      }
    module J = I.For probe target atPoint

    returns-its-ticket : (q : Key empty)
      (p : Tm empty (piT (reply q) (pull (reply q) drop)))
      → O.Sem.val target p tt* a ≡ a
    returns-its-ticket q p = sym (J.Val p tt* tt* tt* tt* a refl)
