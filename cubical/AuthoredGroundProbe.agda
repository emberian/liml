{-# OPTIONS --cubical --safe --guardedness #-}
module AuthoredGroundProbe where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.Nat.Base using (suc)
open import Cubical.Data.List.Base using (List; []; _∷_)
import AuthoredResidentSyntax as F
import AuthoredResidentScope as Scope
import AuthoredResidentPublication as Pub
import AuthoredResidentElaboration as El
import AuthoredMethodReceipt as Receipt
import InternalOperationResident as Resident
import ScopedOperation as O

open Resident.Example using (module P; S)

-- An ordinary lexical client. Choose a fresh call argument independently
-- of the suggestion. After its return, here names the badge/returned key
-- and the previous slot names the ticket.
report : (a : Bool) → ∀ {n} → Scope.Block Scope.client 1 (suc n)
report a = Scope.perform F.here (F.lit a)
  (Scope.answer (F.ref F.here) (F.ref (F.there F.here)))

-- The client returns already observed ground data. Moving that return
-- follows the supplied clock to the actual reached world.
move-ground : ∀ {ℓ} {X : Type ℓ} {u z : Bool} (p : u ≡ z) (x : X) →
  P.move {A = λ _ → X} p (P.ret x) ≡ P.ret x
move-ground {X = X} {u = u} p x = J
  (λ z q → P.move {A = λ _ → X} q (P.ret x) ≡ P.ret x)
  (substRefl {B = P.Program (λ _ → X)} (P.ret x)) p

groundWords : F.Mode → Bool → Scope.Fields → List Bool
groundWords F.scalar z (badge , t) = z ∷ t ∷ badge ∷ []
groundWords F.packet z (key , t) = z ∷ key ∷ t ∷ []

module At (s : F.Mode) (k w a : Bool) where
  Result = El.Method.Result s k w a
  Method = O.One.Method S (Scope.op s k)

  read : (z : Bool) → Result z → Scope.Fields
  read z rr = Scope.observe s k w a (z , rr)

  exec : (m : Method) → ∀ {n} (ρ : F.Env n) (suggested : Bool) →
    Pub.use Scope.root Scope.pair (report a) ρ w (Pub.offered s k suggested m) ≡
    P.bind (m w (El.argument s k w a)) (λ z rr → P.ret (read z rr))
  exec m ρ suggested = cong (P.bind (m w (El.argument s k w a)))
    (funExt λ z → funExt λ rr → move-ground (fst (snd rr)) (read z rr))

-- Specialization of the ground fields to the fixed ABI recovers the
-- normalizer's full receipt observation at this reached world.
read-exact : (s : F.Mode) (k w a z : Bool) (rr : El.Method.Result s k w a z) →
  groundWords s z (At.read s k w a z rr) ≡ Receipt.At.read s k w a z rr
read-exact F.scalar k w a z rr = refl
read-exact F.packet k w a z rr = refl
