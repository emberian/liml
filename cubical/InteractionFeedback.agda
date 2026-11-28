{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionFeedback where

open import Cubical.Foundations.Prelude
import ResidentProtocol as RP
open RP using (Signature)
open Signature
open import InteractionMachine using (Live; offer; react)
import InteractionMachine as IM

private variable ℓ ℓq : Level

Shape : (S : Signature ℓ ℓ ℓ) (Q : World S → Type ℓq) → World S → Type (ℓ-max ℓ ℓq)
Shape S Q s = Σ[ o ∈ Command S s ] ((a : Answer S s o) → Q (next S s o a))

node : ∀ {S : Signature ℓ ℓ ℓ} {s} → Shape S (Live S) s → Live S s
offer (node d) = d .fst
react (node d) a = d .snd a

coiter : ∀ {S : Signature ℓ ℓ ℓ} {Q : World S → Type ℓq}
       → (∀ {s} → Q s → Shape S Q s) → ∀ {s} → Q s → Live S s
offer (coiter δ q) = δ q .fst
react (coiter δ q) a = coiter δ (δ q .snd a)

-- One reply guards one recursive call. Both the new world and the available
-- recursion states may depend on the actual command and its admitted answer.
module Unfold {ℓ ℓq : Level} (S : Signature ℓ ℓ ℓ) (Q : World S → Type ℓq)
              (label : ∀ {s} → Q s → Command S s)
              (advance : ∀ {s} (q : Q s) (a : Answer S s (label q)) → Q (next S s (label q) a)) where

  Interpreter = ∀ {s} → Q s → Live S s

  run : Interpreter
  offer (run q) = label q
  react (run q) a = run (advance q a)

  layer : Interpreter → Interpreter
  layer f q = node (label q , λ a → f (advance q a))

  Equations : Interpreter → Type _
  Equations f = ∀ {s} (q : Q s) → f q ≡ layer f q

  computes : Equations run
  offer (computes q i) = label q
  react (computes q i) a = run (advance q a)

  -- A candidate can respect the equation by a path, including a path of
  -- changing commands, answer types and successor worlds. Give its mapping
  -- cylinder a transition. Both ends then commute strictly with coiteration.
  module Comparison (f : Interpreter) (eq : Equations f) where
    data Cylinder (s : World S) : Type (ℓ-max ℓ ℓq) where
      state : Q s → Cylinder s
      live  : Live S s → Cylinder s
      seam  : (q : Q s) → live (f q) ≡ state q

    on-live : ∀ {s} → Live S s → Shape S Cylinder s
    on-live m = offer m , λ a → live (react m a)

    transition : ∀ {s} → Cylinder s → Shape S Cylinder s
    transition (live m) = on-live m
    transition (state q) = label q , λ a → state (advance q a)
    transition (seam q i) =
      (cong on-live (eq q) ∙ (λ j → label q , λ a → seam (advance q a) j)) i

    interpret : ∀ {s} → Cylinder s → Live S s
    interpret = coiter {S = S} {Q = Cylinder} transition

    live-law : ∀ {s} (m : Live S s) → interpret (live m) ≡ m
    offer (live-law m i) = offer m
    react (live-law m i) a = live-law (react m a) i

    state-law : ∀ {s} (q : Q s) → interpret (state q) ≡ run q
    offer (state-law q i) = label q
    react (state-law q i) a = state-law (advance q a) i

    compares : ∀ {s} (q : Q s) → f q ≡ run q
    compares q = sym (live-law (f q)) ∙ cong interpret (seam q) ∙ state-law q

  unique : (f : Interpreter) → Equations f → ∀ {s} (q : Q s) → f q ≡ run q
  unique = Comparison.compares
