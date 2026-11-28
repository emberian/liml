{-# OPTIONS --cubical --safe --guardedness #-}
module AuthoredHandler where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_)
open import Cubical.Data.Sigma.Properties using (Σ-contractSnd)
open import Cubical.Data.Unit.Base using (tt*)
import ReflectedProgram
import HandlerRepresentation
import ResidentProtocol as RP

-- Realizability at an instrument's interface. The program for a method
-- is generated command syntax packaged with its actual lexical environment.
-- The test below also works for a declared ABI whose private result must be
-- decoded before a different vat can run the waiting continuation.
module At {s m : Level} (Atom : Type s) (Edge : Atom → Atom → Type s)
  (X : Type m) (F : X → Type m) (gate : X → X → X)
  (name : Atom → X) (edge : (a b : Atom) → Edge a b → name a ≡ name b)
  (S : RP.Signature m m m) (State : RP.Signature.World S → X → Type m) where

  module Code = ReflectedProgram.Hosting Atom Edge X F gate name edge
  module I = HandlerRepresentation.At S Code.M.signature State

  module ABI (Result : (x : I.L.World) → I.L.Command x → X → Type m)
             (decode : ∀ x o z → Result x o z → I.AnswerAt x o z) where

    Package = (x : I.L.World) (y : X) → State x y → (o : I.L.Command x) → Code.Closure (Result x o) y

    method : Package → I.Methods
    method code x y h o = Code.P.bind (Code.meaning (code x y h o))
                                     (λ z v → Code.P.ret (decode x o z v))

    -- The continuation observes the complete sequence of target operations
    -- performed by the loaded source code before this decoding step.
    exposes : (code : Package) (x : I.L.World) (y : X) (h : State x y) (o : I.L.Command x)
      → Code.P.Play (method code x y h o) ≃ Code.P.TwoPlays
        (λ z v → Code.P.ret (decode x o z v)) (Code.meaning (code x y h o))
    exposes code x y h o = Code.P.sequence-equiv _ (Code.meaning (code x y h o))

    code-runs : (code : Package) (x : I.L.World) (y : X) (h : State x y) (o : I.L.Command x)
      → Code.P.Play (method code x y h o) ≃ Code.P.Play (Code.meaning (code x y h o))
    code-runs code x y h o = exposes code x y h o ∙ₑ Σ-contractSnd (λ _ → tt* , (λ { tt* → refl }))

    -- The same code and lexical environment are used in both witnesses.
    -- No choice principle turns merely existing code into a deployment.
    Probes : I.Interpreter → Type _
    Probes interp = Σ[ code ∈ Package ] method code ≡ I.extract interp

    Deployment : I.Interpreter → Type _
    Deployment interp = Σ[ code ∈ Package ] I.SameRuns (I.compile (method code)) interp

    from-probes : (interp : I.Interpreter) → Probes interp → Deployment interp
    from-probes interp (code , p) =
      code , I.sufficient {m = I.compile (method code)} {n = interp} (I.recover-method (method code) ∙ p)

    to-probes : (interp : I.Interpreter) → Deployment interp → Probes interp
    to-probes interp (code , same) = code ,
      sym (I.recover-method (method code)) ∙ I.separate {m = I.compile (method code)} {n = interp} same
