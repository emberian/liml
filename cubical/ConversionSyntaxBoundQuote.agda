{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxBoundQuote where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
open import Cubical.Data.Bool using (Bool; false; true; isSetBool; false≢true)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.Data.Empty.Base using (⊥)
import Cubical.HITs.PropositionalTruncation as Tr
import ConversionSyntaxReflected as C
import ConversionSyntaxRelation
import EffectFiniteObservation
import ReflectedFreeTheorems
import ReflectedProgram
import ReflectedRelationBase as B

private
  module Interface = ReflectedProgram.ClockReceipt
  module RR = ConversionSyntaxRelation.Over Unit (λ _ _ → Unit)
  module O = RR.O
  module S = RR.S
  module Src = RR.Src
  module Free = ReflectedFreeTheorems.For Unit (λ _ _ → Unit)

-- The same one-query interface works for every inhabited ticket type.
-- In this environment the resident has a warrant and no Boolean-valued
-- classifier for the opaque reply. The target Agda program may use one.
module Opaque (X : Type₀) (warrant : X) where
  ground : O.Ground ℓ-zero
  O.Ground.World ground = Unit
  O.Ground.Ticket ground _ = X
  O.Ground.policy ground _ _ = tt
  O.Ground.point ground _ = tt
  O.Ground.edge ground _ _ _ = refl

  module R = Src.Run ground
  module P = R.L.P
  module Rel = RR.For ground ground (Free.indiscrete ground ground)
  open Interface using (Γ; clock; permit; route)

  out = S.bool (S.names Γ)
  env : R.M.Env Γ
  env = tt* , warrant
  env-related : Rel.K.envR Γ env env
  env-related = tt* , tt*
  module T = Rel.T out {env} {env} env-related

  Result : Unit → Type₀
  Result w = R.M.El out (env , w)

  -- Even two distinct replies to the same query can occur in related
  -- executions. A clock instruction similarly accepts its unique reply.
  all-answers : ∀ {x y s o u} (d : Rel.Related {x} {y} s o u)
                (v : R.Response x o) (w : R.Response y u) → Rel.replyR d v w
  all-answers (Rel.at-port tag evidence) _ _ = tt*
  all-answers (Rel.at-path point square) _ _ = tt*

  all-plays : ∀ {x y s p q} (d : T.ProgramR {x} {y} s p q)
              (ρ : P.Play p) (τ : P.Play q) → T.PlayR d ρ τ
  all-plays (T.retR result) _ _ = tt*
  all-plays (T.callR op k) (v , ρ) (w , τ) =
    let a = all-answers op v w in a , all-plays (k v w a) ρ τ

  UniformResult : P.Program Result tt → Type₀
  UniformResult p = (ρ τ : P.Play p) → lower (P.value p ρ) ≡ lower (P.value p τ)

  -- Quantifies over every reflected program, including lets, branches,
  -- key conversions, and requests at either channel.
  uniform : (s : Src.Code Γ clock out) → UniformResult (R.run s env)
  uniform s ρ τ = B.sameBit (lower (T.valueR {d = d} {ρ = ρ} {τ = τ} (all-plays d ρ τ)))
    where d = Rel.fundamental s {env} {env} env-related

  query : R.Op tt
  query = R.query C.instrument
    (R.M.val-key clock env , R.M.val permit env , λ v → R.M.val-key route (env , v))

  tree : (X → Bool) → P.Program Result tt
  tree f = P.call query (λ v → P.ret (lift (f v)))

  module Finite = EffectFiniteObservation.For R.signature Result

  one-visible-call : (f : X → Bool) → Finite.Bounds 2 (tree f)
  one-visible-call _ _ = tt*

  Quotes : (X → Bool) → Type₀
  Quotes f = Σ[ s ∈ Src.Code Γ clock out ] R.run s env ≡ tree f

  Constant : (X → Bool) → Type₀
  Constant f = (u v : X) → f u ≡ f v

  quotes-constant : (f : X → Bool) → Quotes f → Constant f
  quotes-constant f (s , equality) u v =
    subst UniformResult equality (uniform s) (u , tt*) (v , tt*)

  literal : Bool → Src.Code Γ clock out
  literal b = Src.ask C.instrument clock permit route
    (Src.returnᶜ (S.inst (S.inst (S.bit b) (S.lift-name S.drop)) (S.plug route)))

  constant-quotes : (f : X → Bool) → Constant f → Quotes f
  constant-quotes f same = literal (f warrant) ,
    cong (P.call query) (funExt λ v → cong (λ b → P.ret (lift b)) (same warrant v))

  exact : (f : X → Bool) → Tr.∥ Quotes f ∥₁ ≃ Constant f
  exact f = propBiimpl→Equiv Tr.squash₁ prop (Tr.rec prop (quotes-constant f))
    (λ same → Tr.∣ constant-quotes f same ∣₁)
    where prop = isPropΠ λ u → isPropΠ λ v → isSetBool (f u) (f v)

module BooleanReply where
  open Opaque Bool false
  echo = tree (λ b → b)

  bounded : Finite.Bounds 2 echo
  bounded = one-visible-call (λ b → b)

  no-quotation : Quotes (λ b → b) → ⊥
  no-quotation source = false≢true (quotes-constant (λ b → b) source false true)
