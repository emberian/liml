{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGuardedFamilyModel where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.List.Base using (List; [])
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeObservationSource as O
import GenerativeObservationDispatch as Run
import GenerativeGuardedFamily as Source
import GenerativeGuardedFamilyMeaning as Meaning

module Model {ℓ} (sig : Source.Signature) (K Ticket : Type ℓ) (Answers : K → Ticket → Type ℓ) where
  module F = Source.Language sig
  module M = Run.Model F.Method K Ticket Answers
  module Base = Meaning.Over sig K M.Paid
  module W = M.W
  module D = M.D

  read-at : ∀ {Γ} {s : G.Tel Γ} (ρ : D.Env Γ) → W.WEnv s ρ → O.Operand s → M.Paid
  read-at ρ η p = M.value p ρ η

  module At (provider : Base.Registry) where
    module Q = Base.At provider

    family : ∀ {Γ Ω} {s : G.Tel Γ} (a : F.Authored s Ω) (ρ : D.Env Γ)
      → W.WEnv s ρ → K → Q.Values Ω → Type ℓ
    family a ρ η = Q.Holds (F.map-family (read-at ρ η) a)

    due : ∀ {Γ Ω} {s : G.Tel Γ} (t : F.Telescope s Ω) (ρ : D.Env Γ)
      → W.WEnv s ρ → K → Q.Values Ω → Type ℓ
    due t ρ η = Q.Due (F.map-scope (read-at ρ η) t)

    -- The external predicate exposed by this syntax is a genuine
    -- family on prior paid worlds. A name alone cannot supply its reads.
    predicate : ∀ {Γ} {s : G.Tel Γ} (v : G.Valid s) → F.Authored s [] → K →
      W.I.World (W.B.worlds s) → Type ℓ
    predicate {s = s} v f c w = family f (W.I.env (W.B.worlds s) w) (W.read-vars {s = s} (W.B.variables v) w) c tt*

-- Existing Boolean methods have exactly this formation rule. Their
-- authorization and their answer are the installed runtime operations.
boolean : Type → Source.Signature
Source.Signature.Sort (boolean _) = Unit
Source.Signature.Method (boolean Addr) = Addr
Source.Signature.result (boolean _) _ = tt
Source.Signature.Constant (boolean _) _ = Bool

module Boolean {ℓ} (Addr : Type) (K Ticket : Type ℓ) (Answers : K → Ticket → Type ℓ) where
  module M = Model (boolean Addr) K Ticket Answers
  table : M.M.Installation → M.Base.Registry
  M.Base.Registry.Carrier (table _) _ = Lift Bool
  M.Base.Registry.literal (table _) b = lift b
  M.Base.Registry.Permit (table t) c m (k , u , r) = M.M.Installation.CanRead t c m k u r
  M.Base.Registry.read (table t) c m (k , u , r) g = lift (M.M.Installation.observe t c m k u r g)
