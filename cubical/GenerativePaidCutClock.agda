{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativePaidCutClock where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (equivFun)
open import Cubical.Data.Bool using (Bool; not≢const)
open import Cubical.Data.Empty.Base using (⊥)
import PureLambdaNormal as L
import GenerativeTelescope as G
import GenerativeReadback as R
import GenerativePaidCutSquare
import GenerativeCutRealization
import GenerativeSemanticEta
import GenerativePinnedPacket as Packet
import TwoPort as Port

open Packet using (Ticket; Address; Γ; S; Payload; derivation; body; ok; env; Clock; origin; module D)
private module Route = GenerativePaidCutSquare.Model Port.TwoPort Ticket (λ k _ → Address k) using (paid-square)
private module Eta = GenerativeSemanticEta.Model Port.TwoPort Ticket (λ k _ → Address k) using (pair-eta)
private module X = GenerativeCutRealization.Model Port.TwoPort Ticket (λ k _ → Address k) using (Due; pay; run)

-- Start from the original world of the authored two-port packet. The
-- operator may change the receiving dictionary by transporting it around
-- a physical clock, while the resident expands the packet by eta.
abstract
  due : X.Due S (env Port.standard)
  due = equivFun (X.pay S (env Port.standard)) (origin , refl)

cut : (p : Clock) → Path (Σ (D.Env Γ) (X.Due S))
  (env Port.standard , due) (env Port.standard , subst (λ k → X.Due S (env k)) p due)
cut p i = env (p i) , subst-filler (λ k → X.Due S (env k)) p due i

expanded : G.Has S Payload (L.pairT (L.firstT body) (L.secondT body))
expanded = R.pair-eta ok derivation

start : Bool
start = lower (snd (X.run ok derivation (env Port.standard) due))

arrival : Clock → Bool
arrival p = lower (snd (X.run ok expanded (env Port.standard) (snd (cut p i1))))

-- The diagonal of the actual receiver square runs from the original
-- authored term to the eta-expanded term at the new cut.
carried-bit : (p : Clock) → subst Port.Address p start ≡ arrival p
carried-bit p = fromPathP {A = λ i → Port.Address (p i)} λ i → lower (snd (square i i))
  where
  square = Route.paid-square ok {d = derivation} {h = expanded} {e = L.eq-eta-pair body}
    (Eta.pair-eta ok derivation) (cut p)

different-arrivals : arrival Port.swap ≡ arrival refl → ⊥
different-arrivals same = not≢const start (sym (Port.rename start) ∙ carried-bit Port.swap
  ∙ same ∙ sym (carried-bit refl) ∙ substRefl {B = Port.Address} {x = Port.standard} start)
