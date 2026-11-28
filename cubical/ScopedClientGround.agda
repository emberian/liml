{-# OPTIONS --cubical --safe --guardedness #-}
module ScopedClientGround where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (_∷_)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sum.Base using (inr)
open import ReplyUniverse using (Words; Ty; address)
import ReplyUniverseProtocol as Protocol
import ScopedOperation as O
import ScopedOperationSource as Src

-- A provider selects one of the declared queries for the caller's input.
-- A successful operation carries the choice and its own receiving-cut
-- evidence. The caller only needs the signature and its scoped slot.
module Scope (Grant : ℕ → ℕ → ℕ → Type) (Input : Type) (Choice : Input → Type)
             (query : (h : Input) → Choice h → Ty) where
  module M = Protocol.Model Grant

  lookup : O.Operation Words
  O.Operation.Arg lookup _ = Input
  O.Operation.Reply lookup w h = ℕ
  O.Operation.next lookup w h n = n ∷ w
  O.Operation.Law lookup w h n z p = Σ[ a ∈ Choice h ] M.C.Evidence (address (query h a) w) n

  module L = O.One M.signature lookup
  Out : Words → Type
  Out _ = ℕ

  Installed : Type₁
  Installed = ∀ w (h : Input) → Src.Source M.signature (O.atEnd lookup w h) w

  method : ((h : Input) → Choice h) → Installed
  method choose w h = Src.ask (M.supply (query h (choose h))) λ { (n , grant) →
    Src.pure (n , refl , choose h , grant) }

  client : ∀ w → Input → Src.Source (O.Extend M.signature lookup) Out w
  client w h = Src.ask (inr h) (λ v → Src.pure (fst (snd v)))

  link : ∀ {B w} → Installed → Src.Source (O.Extend M.signature lookup) B w → M.P.Program B w
  link provider c = Src.compile (Src.declare lookup provider c)

  heap : ∀ {B w} → L.Method → Src.Source (O.Extend M.signature lookup) B w → M.P.Program B w
  heap d c = L.close d (Src.compile c)

  same-machine : ∀ {B w} (d : Installed) (c : Src.Source (O.Extend M.signature lookup) B w) →
    heap (λ w a → Src.compile (d w a)) c ≡ link d c
  same-machine d c = refl

  run : ((h : Input) → Choice h) → ∀ w → Input → M.P.Program Out w
  run choose w h = link (method choose) (client w h)

  resolved : ((h : Input) → Choice h) → ∀ w → Input → M.P.Program Out w
  resolved choose w h = M.P.call (M.supply (query h (choose h))) (λ v → M.P.ret (fst v))

  whole-run : ∀ choose w h → run choose w h ≡ resolved choose w h
  whole-run choose w h i = M.P.call (M.supply (query h (choose h))) λ v →
    substRefl {B = M.P.Program Out} (M.P.ret (fst v)) i
