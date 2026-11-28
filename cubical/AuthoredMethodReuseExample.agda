{-# OPTIONS --cubical --safe --guardedness #-}
module AuthoredMethodReuseExample where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Nat.Base using (suc)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (tt*)
import AuthoredResidentSyntax as F
import AuthoredResidentElaboration as El
import AuthoredPinnedBehavior as Pin
import AuthoredResidentBehavior as B
import AuthoredResidentScope as Scope
import AuthoredResidentPublication as Pub
import InternalOperationResident as Resident
import ScopedOperationSource as Lex
import ScopedClientProbe as Probe

open Resident.Example using (module M; module P; S; query; Answer)

-- At delivery the primitive question has pushed a badge and ticket. The
-- third stack slot still holds the argument supplied by the live caller.
zero-method echo-method : ∀ {n} → F.Method (suc (suc n))
zero-method = F.deliver (F.lit false) (F.lit false) (F.lit false)
echo-method = F.deliver (F.lit false) (F.ref (F.there (F.there F.here))) (F.lit false)

zero-offer echo-offer : ∀ {n} → Bool → F.Producer n
zero-offer k = F.offer F.scalar (F.lit k) (F.lit false) zero-method
echo-offer k = F.offer F.scalar (F.lit k) (F.lit false) echo-method

-- Equality of the entire one-shot interaction, even for a consumer
-- entitled to retain the scalar badge. Both producer and method are open.
pinned-at-suggestion : ∀ {n} k (ρ : F.Env n) w →
  Pin.pinned (zero-offer k) ρ w ≡ Pin.pinned (echo-offer k) ρ w
pinned-at-suggestion k ρ w = refl

at-suggestion : ∀ {n} k (ρ : F.Env n) w →
  El.dispatch-semantics (zero-offer k) ρ w ≡ El.dispatch-semantics (echo-offer k) ρ w
at-suggestion k ρ w = refl

compiled-at-suggestion : ∀ {n} k (ρ : F.Env n) w →
  Lex.compile (El.Submission.source (zero-offer k) ρ w) ≡
  Lex.compile (El.Submission.source (echo-offer k) ρ w)
compiled-at-suggestion k ρ w = El.Submission.exact (zero-offer k) ρ w ∙
  at-suggestion k ρ w ∙ sym (El.Submission.exact (echo-offer k) ρ w)

pinned-agreement : ∀ {n} k → B.Pinned.Agree (zero-offer {n} k) (echo-offer k)
pinned-agreement k ρ w word = refl

ambient-agreement : ∀ {n} k → B.Ambient.Agree (zero-offer {n} k) (echo-offer k)
ambient-agreement k ρ w word = refl

-- Supply the same genuine physical answer whenever a question is issued.
-- The two methods below issue exactly one, so their complete play is (r,⋆).
private
  play : ∀ {X : Bool → Type} {w} (r : Answer) (t : P.Program X w) → P.Play t
  play r (P.ret v) = tt*
  play r (P.call c f) = r , play r (f r)

  observe : ∀ {X : Bool → Type} {w} → ((z : Bool) → X z → Bool) →
    Answer → P.Program X w → Bool
  observe project r t = project (P.end t (play r t)) (P.value t (play r t))

module At {n} (k : Bool) (ρ : F.Env n) (offered-at : Bool) where
  module Client = Probe.Test S (Scope.op F.scalar k)

  installed : F.Method (suc (suc n)) → Client.L.Method
  installed m = M.Driver.method (El.driver F.scalar ρ k false m offered-at)

  runs-authored : (m : F.Method (suc (suc n))) (w a : Bool) →
    installed m w (a , tt*) ≡ El.Method.interpret F.scalar k w a m (F.push a (F.push w ρ)) w
  runs-authored m w a = refl

  ticket : (w a z : Bool) → El.Method.Result F.scalar k w a z → Bool
  ticket w a z rr = fst (fst rr)

  zero-ticket : (w a : Bool) (r : Answer) →
    observe (ticket w a) r (installed zero-method w (a , tt*)) ≡ false
  zero-ticket w a r = refl

  echoed-ticket : (w a : Bool) (r : Answer) →
    observe (ticket w a) r (installed echo-method w (a , tt*)) ≡ a
  echoed-ticket w a r = refl

  -- A caller retaining the actual invocation may substitute one installed
  -- provider for the other exactly at arguments equal to the suggestion.
  CallsAgree : Bool → Bool → Type
  CallsAgree w a = installed zero-method w (a , tt*) ≡ installed echo-method w (a , tt*)

  exact-argument : (w a : Bool) (r : Answer) →
    (CallsAgree w a → a ≡ false) × (a ≡ false → CallsAgree w a)
  exact-argument w a r =
    (λ eq → sym (sym (zero-ticket w a r) ∙ cong (observe (ticket w a) r) eq ∙ echoed-ticket w a r)) ,
    (λ eq → subst (CallsAgree w) (sym eq) refl)

  -- The separating invocation can occur at any call cut. Request, physical
  -- response, scalar law badge, and endpoint are the same on both sides.
  methods-differ : (w : Bool) (r : Answer) →
    installed zero-method w (true , tt*) ≡ installed echo-method w (true , tt*) → ⊥
  methods-differ w r eq = false≢true (sym (fst (exact-argument w true r) eq))

  probes-differ : (w : Bool) (r : Answer) →
    Client.L.close (installed zero-method) (Lex.compile (Client.probe w (true , tt*))) ≡
    Client.L.close (installed echo-method) (Lex.compile (Client.probe w (true , tt*))) → ⊥
  probes-differ w r eq = methods-differ w r
    (sym (Client.call-returns-method (installed zero-method) w (true , tt*)) ∙ eq ∙
     Client.call-returns-method (installed echo-method) w (true , tt*))

  no-client-agreement : Client.All (installed zero-method) (installed echo-method) → ⊥
  no-client-agreement all = probes-differ true (false , lift false)
    (Client.restrict all true (true , tt*))

-- An authored publication client ignores the suggestion, passes true, and
-- reports the returned ticket. This compiles through the lexical scope.
override : ∀ {n} → Scope.Block Scope.client 1 (suc n)
override = Scope.perform F.here (F.lit true)
  (Scope.answer (F.ref (F.there F.here)) (F.lit false))

module Published {n} (k : Bool) (ρ : F.Env n) (w : Bool) where
  compiled : F.Producer n → P.Program (Scope.Output Scope.pair) w
  compiled p = Lex.compile (Scope.Written.run Scope.root Scope.pair (Pub.publish p override) ρ w)

  dialogue : Bool → P.Program (Scope.Output Scope.pair) w
  dialogue t = P.call (query false k) λ _ → P.ret (t , false)

  private
    step : (t : Bool) → P.move refl (P.ret {A = Scope.Output Scope.pair} {x = k} (t , false)) ≡ P.ret (t , false)
    step t = substRefl {B = P.Program (Scope.Output Scope.pair)} (P.ret (t , false))

  zero-run : compiled (zero-offer k) ≡ dialogue false
  zero-run = Pub.compile-publication Scope.root Scope.pair (zero-offer k) override ρ w ∙
    (λ i → P.call (query false k) λ _ → step false i)

  echo-run : compiled (echo-offer k) ≡ dialogue true
  echo-run = Pub.compile-publication Scope.root Scope.pair (echo-offer k) override ρ w ∙
    (λ i → P.call (query false k) λ _ → step true i)

  separates : (r : Answer) → compiled (zero-offer k) ≡ compiled (echo-offer k) → ⊥
  separates r eq = false≢true (cong (observe (λ _ → fst) r) (sym zero-run ∙ eq ∙ echo-run))
