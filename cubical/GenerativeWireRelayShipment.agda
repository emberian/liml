{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeWireRelayShipment where

open import Cubical.Foundations.Prelude hiding (Sub)
import DependentInterface
import GenerativeTelescopeSubstitution as S
import GenerativeAnnotatedMap as M
import GenerativeMapCongruence
import GenerativeWireShipment as Wire
import GenerativeWireDispatch
import GenerativeWireRelay
import GenerativeWireRelayFusion

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  private module I = DependentInterface.Model Key Ticket using (substitute)
  private module Env = GenerativeWireDispatch.Model Key Ticket Answers using (module At; independent)
  private module Flow = GenerativeWireRelayFusion.Model Key Ticket Answers using (module At)
  private module Paths = GenerativeMapCongruence.Model Key Ticket Answers using (Fixed; module At)

  module Joined (agree : Paths.Fixed) {Γ Δ Θ a b} (l r : Wire.Payload)
    (paid : GenerativeWireRelay.Check.Receipt {Γ} {Δ} {Θ} {a} {b} l r) where
    private
      module C = GenerativeWireRelay.Check.Compile {Γ} {Δ} {Θ} {a} {b} l r paid
        using (origin; target; composite; fused; code; wire; wrote; reopens)
      module P = Env.At C.code using (family; σ; execute; Replay; module Loaded)
      module Opened = P.Loaded (snd (snd C.reopens)) using (local; route; V; X; paid)
      module Staged = Flow.At l r paid using (direct; staged; fusion; result; execute)
      certified : S.SubFit C.origin C.target P.σ
      certified = M.formMap {T = C.origin} {U = C.target} (Wire.Code.operands C.code) Opened.V Opened.X Opened.paid
      module Maps = Paths.At.Run agree C.origin C.target Opened.X P.σ certified using (along)

    abstract
      map-agrees : Opened.route ≡ Staged.direct
      map-agrees = Maps.along C.composite C.wrote C.fused

      regenerated : P.execute (snd (snd C.reopens)) ≡ (Staged.staged , Staged.result)
      regenerated = (λ i → map-agrees i , I.substitute {A = P.family} (map-agrees i) Opened.local)
        ∙ (λ i → Staged.fusion i , Staged.execute i)

    -- The final vat runs the ordinary unindexed receiver. It may produce
    -- a fresh parse and new proofs of every individual map entry.
    -- Its world action, clock tracks and returned evidence agree jointly
    -- with replaying the two original packets through their middle cut.
    replay : (received : Wire.Receipt C.wire) → let
      layout = Wire.unique (fst received) C.code (fst (snd received) ∙ sym (fst (snd C.reopens)))
      in PathP (λ i → Env.At.Replay (layout i))
        (Env.At.execute (fst received) (snd (snd received))) (Staged.staged , Staged.result)
    replay received = Env.independent C.wire received C.reopens ▷ regenerated
