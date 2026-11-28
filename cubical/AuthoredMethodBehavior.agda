{-# OPTIONS --cubical --safe --guardedness #-}
module AuthoredMethodBehavior where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; false; true; _≟_)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.List.Base using (List)
open import Cubical.Data.List.Properties using (discreteList)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Data.Sigma.Properties using (discreteΣ)
open import Cubical.Relation.Nullary using (Discrete; Discrete→isSet; Dec; yes; no; ¬_)
import AuthoredFiniteInput as Input
import AuthoredResidentSyntax as F
import AuthoredResidentScope as Scope
import AuthoredResidentPublication as Pub
import AuthoredResidentElaboration as El
import AuthoredResidentBehavior as B
import AuthoredMethodReceipt as Reader
import AuthoredResponseTree as T
import AuthoredFaithfulReadback as Faithful
import ScopedOperation as O
import ScopedClientProbe as Probe
import ScopedOperationSource as Lex
import InternalOperationResident as Resident

open Resident.Example using (module P; module M; S; Wire)
Body : ℕ → Type
Body n = F.Method (suc (suc n))

private
  wire? : Discrete Wire
  wire? = discreteΣ _≟_ (λ _ → discreteΣ _≟_ (λ _ → _≟_))

-- Capture the source environment now and supply the actual arguments later.
invoke : ∀ {n} (s : F.Mode) key → Body n → F.Env n →
  (w a : Bool) → P.Program (El.Method.Result s key w a) w
invoke s key m ρ w a = El.Method.interpret s key w a m (F.push a (F.push w ρ)) w

build : ∀ {n} (s : F.Mode) key → Body n → F.Env n → O.One.Method S (Scope.op s key)
build F.scalar key m ρ w x = invoke F.scalar key m ρ w (fst x)
build F.packet key m ρ w x = invoke F.packet key m ρ w (fst x)

at-call : ∀ {n} (s : F.Mode) key (m : Body n) ρ w a →
  build s key m ρ w (El.argument s key w a) ≡ invoke s key m ρ w a
at-call F.scalar key m ρ w a = refl
at-call F.packet key m ρ w a = refl

ext : ∀ {n v} (s : F.Mode) key (p : Body n) ρ (q : Body v) δ →
  (∀ w a → invoke s key p ρ w a ≡ invoke s key q δ w a) →
  build s key p ρ ≡ build s key q δ
ext F.scalar key p ρ q δ same = funExt λ w → funExt λ x → same w (fst x)
ext F.packet key p ρ q δ same = funExt λ w → funExt λ x → same w (fst x)

module At (s : F.Mode) (key : Bool) where
  op = Scope.op s key
  module C = O.One S op
  module Client = Probe.Test S op

  module Trial (w a : Bool) where
    module V = Reader.At s key w a
    module R = B.Readback V.read
    module Reflect = Faithful.For V.read (λ z {x} {y} → V.injective z x y)

    -- This also decides equality of arbitrary finite base programs in the
    -- disclosed receipt family. It allows cuts at which returns are impossible.
    program-discrete : ∀ z → Discrete (P.Program V.Result z)
    program-discrete z p q with T.distinguish wire? (discreteList _≟_) (R.normal p) (R.normal q)
    ... | inl same = yes (Reflect.faithful p q same)
    ... | inr (word , bad) = no (λ eq → bad (cong (λ t → T.observe (R.normal t) word) eq))

    probe = Client.probe w (El.argument s key w a)

    enact : ∀ {n} → Body n → F.Env n → P.Program V.Result w
    enact p ρ = C.close (build s key p ρ) (Lex.compile probe)

    enactment : ∀ {n} (p : Body n) ρ → enact p ρ ≡ invoke s key p ρ w a
    enactment p ρ = Client.call-returns-method (build s key p ρ) w (El.argument s key w a) ∙
      at-call s key p ρ w a

    -- The separating word is supplied to an independently authored client,
    -- and can distinguish an intermediate request as well as a final receipt.
    Separate : ∀ {n v} (p : Body n) (ρ : F.Env n) (q : Body v) (δ : F.Env v) → Type
    Separate p ρ q δ = Σ[ word ∈ T.Word ] ¬ (R.run (enact p ρ) word ≡ R.run (enact q δ) word)

    classify : ∀ {n v} (p : Body n) ρ (q : Body v) δ →
      (invoke s key p ρ w a ≡ invoke s key q δ w a) ⊎ Separate p ρ q δ
    classify p ρ q δ with T.distinguish wire? (discreteList _≟_)
      (R.normal (invoke s key p ρ w a)) (R.normal (invoke s key q δ w a))
    ... | inl same = inl (Reflect.faithful _ _ same)
    ... | inr (word , clash) = inr (word , λ agree → clash
      (R.exact (invoke s key p ρ w a) word ∙
       sym (cong (λ t → R.run t word) (enactment p ρ)) ∙ agree ∙
       cong (λ t → R.run t word) (enactment q δ) ∙ sym (R.exact (invoke s key q δ w a) word)))

  Counter : ∀ {n v} (p : Body n) (ρ : F.Env n) (q : Body v) (δ : F.Env v) → Type
  Counter p ρ q δ = Σ[ w ∈ Bool ] Σ[ a ∈ Bool ] Trial.Separate w a p ρ q δ

  compare : ∀ {n v} (p : Body n) ρ (q : Body v) δ →
    (build s key p ρ ≡ build s key q δ) ⊎ Counter p ρ q δ
  compare p ρ q δ with Input.choose-bit
    {P = λ w → ∀ a → invoke s key p ρ w a ≡ invoke s key q δ w a}
    {X = λ w → Σ[ a ∈ Bool ] Trial.Separate w a p ρ q δ}
    (λ w → Input.choose-bit {P = λ a → invoke s key p ρ w a ≡ invoke s key q δ w a}
      {X = λ a → Trial.Separate w a p ρ q δ} (λ a → Trial.classify w a p ρ q δ))
  ... | inl same = inl (ext s key p ρ q δ same)
  ... | inr bad = inr bad

  Clients : ∀ {n v} (p : Body n) (ρ : F.Env n) (q : Body v) (δ : F.Env v) → Type₁
  Clients p ρ q δ = Client.All (build s key p ρ) (build s key q δ)

  refutes : ∀ {n v} (p : Body n) ρ (q : Body v) δ → Counter p ρ q δ → ¬ Clients p ρ q δ
  refutes p ρ q δ (w , a , word , clash) all = clash
    (cong (λ t → Trial.R.run w a t word) (all _ w (Trial.probe w a)))

  compare-clients : ∀ {n v} (p : Body n) ρ (q : Body v) δ →
    Clients p ρ q δ ⊎ Counter p ρ q δ
  compare-clients p ρ q δ with compare p ρ q δ
  ... | inl path = inl (Client.clients path)
  ... | inr bad = inr bad

  decide-clients : ∀ {n v} (p : Body n) ρ (q : Body v) δ → Dec (Clients p ρ q δ)
  decide-clients p ρ q δ with compare-clients p ρ q δ
  ... | inl all = yes all
  ... | inr bad = no (refutes p ρ q δ bad)

-- Quantification over captured slots and keys is independent of the two
-- invocation coordinates. A disagreement keeps all four and the reply word.
Open : ∀ {n} (s : F.Mode) → Body n → Body n → Type₁
Open {n} s p q = (ρ : F.Env n) (key : Bool) → At.Clients s key p ρ q ρ

OpenCounter : ∀ {n} (s : F.Mode) → Body n → Body n → Type
OpenCounter {n} s p q = Σ[ ρ ∈ F.Env n ] Σ[ key ∈ Bool ] At.Counter s key p ρ q ρ

open-compare : ∀ {n} (s : F.Mode) (p q : Body n) → Open s p q ⊎ OpenCounter s p q
open-compare {n} s p q with Input.select-invocations {n}
  {P = λ ρ key w a → invoke s key p ρ w a ≡ invoke s key q ρ w a}
  {X = λ ρ key w a → At.Trial.Separate s key w a p ρ q ρ}
  (λ ρ key w a → At.Trial.classify s key w a p ρ q ρ)
... | inl all = inl (λ ρ key → At.Client.clients s key (ext s key p ρ q ρ (all ρ key)))
... | inr bad = inr bad

open-decide : ∀ {n} (s : F.Mode) (p q : Body n) → Dec (Open s p q)
open-decide s p q with open-compare s p q
... | inl all = yes all
... | inr (ρ , key , bad) = no (λ all → At.refutes s key p ρ q ρ bad (all ρ key))

-- Apply the positive result to the compiled publication construct, even
-- when its client lives inside another provider and calls earlier methods.
module Publication {k n phase} (γ : Scope.Scope k) (r : Scope.Result phase)
  (c : Scope.Block phase (suc k) (suc n)) (ρ : F.Env n) (w : Bool)
  (key suggestion : F.Expr n) where

  compiled : (s : F.Mode) → Body n → Scope.Row.P.Program (Scope.row γ) (Scope.Output r) w
  compiled s p = Lex.compile (Scope.Written.run γ r
    (Pub.publish (F.offer s key suggestion p) c) ρ w)

  read-key = F.read key ρ
  suggested = F.read suggestion ρ

  with-method : (s : F.Mode) → O.One.Method S (Scope.op s read-key) →
    Scope.Row.P.Program (Scope.row γ) (Scope.Output r) w
  with-method s m = Pub.use γ r c ρ w (Pub.offered s read-key suggested
    (λ u x → Scope.bringP γ (m u x)))

  installs : (s : F.Mode) (p : Body n) →
    compiled s p ≡ with-method s (build s read-key p ρ)
  installs F.scalar p = Pub.compile-publication γ r (F.offer F.scalar key suggestion p) c ρ w
  installs F.packet p = Pub.compile-publication γ r (F.offer F.packet key suggestion p) c ρ w

  congruence : (s : F.Mode) (p q : Body n) → At.Clients s read-key p ρ q ρ →
    compiled s p ≡ compiled s q
  congruence s p q all = installs s p ∙
    cong (with-method s) (At.Client.identifies s read-key (At.Client.restrict s read-key all)) ∙
    sym (installs s q)

-- A disclosed raw method can also be compared without a source expression.
-- Its argument fiber in each of the two signatures is Bool × Unit, so two
-- nested finite decisions suffice even when no source text is available.
private
  bits : ∀ {ℓ} {D : Bool → Type ℓ} → (∀ b → Dec (D b)) → Dec ((b : Bool) → D b)
  bits d with d false
  ... | no bad = no (λ all → bad (all false))
  ... | yes l with d true
  ...   | no bad = no (λ all → bad (all true))
  ...   | yes r = yes λ { false → l ; true → r }

raw-ext : ∀ s key (m h : O.One.Method S (Scope.op s key)) →
  (∀ w a → m w (El.argument s key w a) ≡ h w (El.argument s key w a)) → m ≡ h
raw-ext F.scalar key m h agree = funExt λ w → funExt λ x → agree w (fst x)
raw-ext F.packet key m h agree = funExt λ w → funExt λ x → agree w (fst x)

method-discrete : ∀ s key → Discrete (O.One.Method S (Scope.op s key))
method-discrete s key m h with bits (λ w → bits (λ a →
  At.Trial.program-discrete s key w a w (m w (El.argument s key w a)) (h w (El.argument s key w a))))
... | yes all = yes (raw-ext s key m h all)
... | no bad = no (λ eq → bad (λ w a → cong (λ v → v w (El.argument s key w a)) eq))

method-is-set : ∀ s key → isSet (O.One.Method S (Scope.op s key))
method-is-set s key = Discrete→isSet (method-discrete s key)
