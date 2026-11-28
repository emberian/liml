{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxReplayScan where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty as Empty using (⊥*)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import ConversionSyntaxReflected as C
import HandlerFrontier

module Source {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module K = C.Source Atom Edge
  module O = K.O
  module Growth {m} (Old : O.Ground m) (Fresh : O.Ground.World Old → Type m) where
    open O.Ground Old using (World; policy; Ticket)
    Grown = λ (x : World) → Ticket x ⊎ Fresh x
    New : O.Ground m
    New = record Old { Ticket = Grown }
    module Right = K.Run New
    module RC = HandlerFrontier.Checkpoints Right.signature

    record Event : Type m where
      constructor event
      field
        channel : C.Channel
        caller address : World
        warrant : Grown (policy caller address)
        route : Grown address → World
        received : Fresh address

      successor : World
      successor = route (inr received)

    data Report : Type m where
      clear : Report
      found : ℕ → Event → Report

    Clear : Report → Type m
    Clear clear = Unit*
    Clear (found _ _) = ⊥*

    -- The scanner only consumes the actual captured input. Its offset counts
    -- both channels and visible clock crossings, including reflexive ones.
    scan : ∀ {a y} {A : World → Type a} (offset n : ℕ) (q : Right.L.P.Program A y) →
           RC.Trace n q → Report
    scan j zero q _ = clear
    scan j (suc n) (Right.L.P.ret _) _ = clear
    scan j (suc n) (Right.L.P.call (Right.travel _ _) k) (u , β) = scan (suc j) n (k u) β
    scan j (suc n) (Right.L.P.call (Right.query tag _) k) (inl v , β) = scan (suc j) n (k (inl v)) β
    scan {y = y} j (suc n) (Right.L.P.call (Right.query tag (q , w , route)) k) (inr f , β) =
      found j (event tag y q w route f)

