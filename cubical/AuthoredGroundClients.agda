{-# OPTIONS --cubical --safe --guardedness #-}
module AuthoredGroundClients where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isPropΠ2)
open import Cubical.Data.Bool.Base using (Bool; _≟_)
open import Cubical.Data.Nat.Base using (suc)
open import Cubical.Data.Sigma.Properties using (discreteΣ)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (Discrete; Discrete→isSet; ¬_)
import AuthoredResidentSyntax as F
import AuthoredResidentElaboration as El
import AuthoredResidentScope as Scope
import AuthoredResidentBehavior as B
import AuthoredMethodBehavior as Method
import AuthoredReturnMap as Map
import AuthoredGroundProbe as Probe
import AuthoredMethodFields as Fields
import AuthoredFiniteInput as Input
import AuthoredFaithfulReadback as Faithful
import AuthoredResponseTree as T
import InternalOperationResident as Resident

open Resident.Example using (module P; Wire)

private
  pair? : Discrete Scope.Fields
  pair? = discreteΣ _≟_ (λ _ → _≟_)

  wire? : Discrete Wire
  wire? = discreteΣ _≟_ (λ _ → pair?)

  id-fields : (w : Bool) → Scope.Fields → Scope.Fields
  id-fields _ h = h

  module Ground = B.Readback id-fields
  module GroundFaithful = Faithful.For id-fields (λ _ h → h)

-- Both source offers disclose the same descriptor and suggest the same
-- argument. All remaining lexical slots are fixed at their captured values.
module For {n} (s : F.Mode) (key suggestion : F.Expr n) (ρ : F.Env n)
           (p q : Method.Body n) where
  k = F.read key ρ
  suggested = F.read suggestion ρ
  left = Method.build s k p ρ
  right = Method.build s k q ρ

  Client = Scope.Block Scope.client 1 (suc n)
  module Pub (w : Bool) (c : Client) = Method.Publication Scope.root Scope.pair c ρ w key suggestion

  All : Type
  All = (w : Bool) (c : Client) → Pub.compiled w c s p ≡ Pub.compiled w c s q

  module Call (w a : Bool) where
    module V = Probe.At s k w a
    module R = Map.For V.read (Fields.injective s k w a)
    x = El.argument s k w a
    client = Probe.report a
    compiled = Pub.compiled w client s

    record-call : (m : Method.Body n) → compiled m ≡ R.mapped (Method.build s k m ρ w x)
    record-call m = Pub.installs w client s m ∙ V.exec (Method.build s k m ρ) ρ suggested

    reflect : compiled p ≡ compiled q → left w x ≡ right w x
    reflect path = R.reflect _ _ (sym (record-call p) ∙ path ∙ record-call q)

    Different : Type
    Different = Σ[ word ∈ T.Word ] ¬ (Ground.run (compiled p) word ≡ Ground.run (compiled q) word)

    -- Traverse the raw resident once; relate the resulting positive or
    -- negative evidence back to the ordinary compiled source publication.
    compare : (left w x ≡ right w x) ⊎ Different
    compare with T.distinguish wire? pair?
      (Ground.normal (R.mapped (left w x))) (Ground.normal (R.mapped (right w x)))
    ... | inl eq = inl (R.reflect _ _ (GroundFaithful.faithful _ _ eq))
    ... | inr (word , clash) = inr (word , λ visible → clash
      (Ground.exact (R.mapped (left w x)) word ∙
       sym (cong (λ t → Ground.run t word) (record-call p)) ∙ visible ∙
       cong (λ t → Ground.run t word) (record-call q) ∙ sym (Ground.exact (R.mapped (right w x)) word)))

  uses : left ≡ right → All
  uses eq w c = Pub.congruence w c s p q (Method.At.Client.clients s k eq)

  identifies : All → left ≡ right
  identifies all = Method.raw-ext s k left right (λ w a → Call.reflect w a (all w (Call.client w a)))

  -- Uniqueness applies to these ground outputs, so the correspondence also
  -- identifies evidence for universal agreement with the path of methods.
  full-abstraction : (left ≡ right) ≃ All
  full-abstraction = propBiimpl→Equiv (Method.method-is-set s k left right)
    (isPropΠ2 λ w c → Discrete→isSet (Map.ground-discrete pair? w)
      (Pub.compiled w c s p) (Pub.compiled w c s q)) uses identifies

  Counter : Type
  Counter = Σ[ w ∈ Bool ] Σ[ a ∈ Bool ] Call.Different w a

  classify : All ⊎ Counter
  classify with Input.choose-bit
    {P = λ w → ∀ a → left w (Call.x w a) ≡ right w (Call.x w a)}
    {X = λ w → Σ[ a ∈ Bool ] Call.Different w a}
    (λ w → Input.choose-bit {P = λ a → left w (Call.x w a) ≡ right w (Call.x w a)}
      {X = Call.Different w} (Call.compare w))
  ... | inl same = inl (uses (Method.raw-ext s k left right same))
  ... | inr bad = inr bad

  refutes : Counter → ¬ All
  refutes (w , a , word , apart) all =
    apart (cong (λ t → Ground.run t word) (all w (Call.client w a)))

-- An open producer may compute its disclosed key and suggestion from
-- different variables. The guard for equality uses their actual values in
-- each captured environment and leaves all later call arguments open.
module Open {n} (s : F.Mode) (key suggestion : F.Expr n) (p q : Method.Body n) where
  module E (ρ : F.Env n) = For s key suggestion ρ p q

  All = (ρ : F.Env n) → E.All ρ
  Counter = Σ[ ρ ∈ F.Env n ] E.Counter ρ

  classify : All ⊎ Counter
  classify with Input.select {n}
    {P = λ ρ w → ∀ a → E.left ρ w (E.Call.x ρ w a) ≡ E.right ρ w (E.Call.x ρ w a)}
    {X = λ ρ w → Σ[ a ∈ Bool ] E.Call.Different ρ w a}
    (λ ρ w → Input.choose-bit
      {P = λ a → E.left ρ w (E.Call.x ρ w a) ≡ E.right ρ w (E.Call.x ρ w a)}
      {X = E.Call.Different ρ w} (E.Call.compare ρ w))
  ... | inl same = inl (λ ρ → E.uses ρ (Method.raw-ext s (E.k ρ) (E.left ρ) (E.right ρ) (same ρ)))
  ... | inr bad = inr bad

  refutes : Counter → ¬ All
  refutes (ρ , bad) all = E.refutes ρ bad (all ρ)
