{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherSquareClock where

import ConversionSyntaxHigherCertificateClock as Clock
open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Unit.Base using (Unit; tt*)
open import Cubical.Data.Int using (ℤ; pos; _+_; 0≢1-ℤ)
open import Cubical.Data.Empty.Base using (⊥)
import Cubical.HITs.S1.Base as C
import ConversionSyntaxHigherSquare
import ConversionSyntaxHigherSquareClockLive as LiveClock
import ConversionSyntaxHigherAdequacy as Adequacy

open Clock using (module H; module T; Frame; Job; module B; module VM; redex; direct)
private
  module Q = ConversionSyntaxHigherSquare.Over.At Unit (λ _ _ → Unit) Clock.clock using (execution-agrees; execution-square)
  module A = Adequacy.Over.At Unit (λ _ _ → Unit) Clock.clock using (Live)
  module Rel = Adequacy.Over.At.R Unit (λ _ _ → Unit) Clock.clock using (RelatedEnv)
  module Direct = Adequacy.Over.At.Direct Unit (λ _ _ → Unit) Clock.clock using (eval; invariant)

stage-env : H.I.Env H.Stage Frame
stage-env = tt* , λ p → p

live-env : H.I.Env A.Live Frame
live-env = tt* , λ f → f

environments : Rel.RelatedEnv Frame stage-env live-env
environments = tt* , λ p f r → r

Script = T.Term Frame Job
Tree = Clock.P.Program (λ _ → C.S¹) C.base

port : Tree → C.S¹
port = Clock.port {x = C.base}

machine live : Script → Tree
machine t = VM.run (B.compile-plan (H.Staging.eval t stage-env)) tt*
live t = Direct.eval t live-env tt*

agrees : (t : Script) → machine t ≡ live t
agrees t = Q.execution-agrees t stage-env live-env environments tt*

machine-edge : ∀ {t u : Script} → t T.≈ u → machine t ≡ machine u
machine-edge d i = VM.run (B.compile-plan (H.Staging.invariant d stage-env i)) tt*

live-edge : ∀ {t u : Script} → t T.≈ u → live t ≡ live u
live-edge d i = Direct.invariant d live-env i tt*

ExecutionSquare : ∀ {t u : Script} → t T.≈ u → Type₀
ExecutionSquare {t} {u} d = PathP (λ i → machine-edge d i ≡ live-edge d i) (agrees t) (agrees u)

square : ∀ {t u : Script} (d : t T.≈ u) → ExecutionSquare d
square {t} {u} d = Q.execution-square {t = t} {u = u} d stage-env live-env environments tt*

-- The square at every signed normalization receipt retains the original
-- source and target trees, including the reflected clock crossing.
receipt-square : (k : ℤ) → ExecutionSquare (Clock.receipt k)
receipt-square k = square (Clock.receipt k)

live-loop : redex T.≈ direct → C.ΩS¹
live-loop d i = port (live-edge {t = redex} {u = direct} d i)

-- Calibrate the instrument by its two endpoint comparison paths. A
-- square of port observations transports the measured path to the
-- live trace. The same square takes arbitrary tickets along that trace.
private
  module Gauge {u v : C.S¹} (a : u ≡ C.base) (b : v ≡ C.base) where
    align : u ≡ v → C.ΩS¹
    align = transport (λ j → a j ≡ b j)

    compare : (g : u ≡ v) (h : C.ΩS¹) → PathP (λ i → g i ≡ h i) a b → align g ≡ h
    compare g h square = fromPathP {A = λ j → a j ≡ b j} (λ j i → square i j)

    carry : (g : u ≡ v) (h : C.ΩS¹) → PathP (λ i → g i ≡ h i) a b → (z : C.helix u) →
      subst C.helix b (subst C.helix g z) ≡ subst C.helix h (subst C.helix a z)
    carry g h square z = sym (fromPathP {A = λ i → C.helix (h i)}
      (λ i → subst C.helix (square i) (subst-filler C.helix g z i)))

origin : (t : Script) → port (machine t) ≡ port (live t)
origin t = congS port (agrees t)

port-square : ∀ {t u : Script} (d : t T.≈ u) →
  PathP (λ i → port (machine-edge d i) ≡ port (live-edge d i)) (origin t) (origin u)
port-square d i j = port (square d i j)

private
  module Ports = Gauge (origin redex) (origin direct)

based : port (machine redex) ≡ port (machine direct) → C.ΩS¹
based = Ports.align

coordinate : (t : Script) → C.helix (port (machine t)) → C.helix (port (live t))
coordinate t = subst C.helix (origin t)

module Measured (signed : ℤ → redex T.≈ direct) (trace : (k : ℤ) → live-loop (signed k) ≡ C.intLoop k) where
  compiled-winding : (k : ℤ) → C.winding (based (congS port (machine-edge (signed k)))) ≡ k
  compiled-winding k = congS C.winding
    (Ports.compare (congS port (machine-edge d)) (congS port (live-edge d)) (port-square d) ∙ trace k)
    ∙ C.windingℤLoop k
    where d = signed k

  records-distinguish : ∀ {k j} → machine-edge (signed k) ≡ machine-edge (signed j) → k ≡ j
  records-distinguish {k} {j} h = sym (compiled-winding k)
    ∙ congS (λ p → C.winding (based (congS port p))) h ∙ compiled-winding j

  zero≠turn : machine-edge (signed (pos 0)) ≡ machine-edge (signed (pos 1)) → ⊥
  zero≠turn h = 0≢1-ℤ (records-distinguish {k = pos 0} {j = pos 1} h)

  -- Transport a ticket at the machine's own observed port. Comparing its
  -- coordinates at the two ends recovers the same addition as the
  -- normal-form receipt, for every ticket already present before the run.
  machine-carry : (k : ℤ) (z : C.helix (port (machine redex))) →
    coordinate direct (subst C.helix (congS port (machine-edge (signed k))) z) ≡ coordinate redex z + k
  machine-carry k z =
      Ports.carry (congS port (machine-edge d)) (congS port (live-edge d)) (port-square d) z
    ∙ congS (λ p → subst C.helix p (coordinate redex z)) (trace k ∙ sym (Clock.receipt-clock k))
    ∙ Clock.carry k (coordinate redex z)
    where d = signed k

-- Remove the open identity redex, then follow k full turns in its
-- argument. The VM path distinguishes every integer in this family.
open LiveClock public using (routed; live-trace)
open Measured routed live-trace public
