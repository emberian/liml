{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGuardedGroundQuery where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Bool using (Bool; false; true; _and_; _or_; _≟_; isSetBool)
open import Cubical.Data.Empty.Base using (rec)
open import Cubical.Data.List.Base using (List; []; _∷_; rev)
open import Cubical.Data.Maybe.Base using (just; nothing)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Relation.Nullary using (Dec; no; yes)
open import Agda.Builtin.Nat using (_==_)
import PureLambdaSyntax as L
import GenerativeAnnotatedScope as C
import GenerativeGroundSelectors as Q
import GenerativeGroundOwnership as Owners
import GenerativeGroundStore as Store
import GenerativeNativeCut as Cut
import GenerativeNativeSliceImage as SourceCut
import GenerativeNativeImage as Native
import GenerativeGuardedFamily as Guard
import GenerativeGuardedFamilyModel as Source
import GenerativeGuardedFamilyFinite as Finite
import GenerativeGuardedFamilyWire as Wire
import GenerativeGuardedFamilyWireSubject as Subject
import GenerativeWire as W
import GenerativeWireScope as Decl

sig = Source.boolean ℕ
module S = Guard.Language sig
module Parser = Wire.Language sig
Query = S.Family Subject.Packet []

-- Rows are (method, returned bit, (port, key, ticket)). The full grant
-- table for the source telescope is supplied independently. A provider
-- may authorize neither bit, one bit, or two distinct possible reads.
Row = ℕ × Bool × Cut.Fact

private
  bit-eq : Bool → Bool → Bool
  bit-eq true b = b
  bit-eq false false = true
  bit-eq false true = false

live : List Row → ℕ → Cut.Fact → Bool → Bool
live [] _ _ _ = false
live ((a , b , f) ∷ rows) m p r = ((m == a) and bit-eq b r and Cut.has (f ∷ []) p) or live rows m p r

module FiniteBits (P : Bool → Type) (prop : ∀ b → isProp (P b)) where
  private
    at : (b : Bool) (p q : P b) → Path (Σ Bool P) (b , p) (b , q)
    at b p q i = b , prop b p q i
  cover : Dec (P false) → Dec (P true) → Finite.Cover (Σ Bool P)
  cover (no f) (no t) = Finite.cover [] (λ { (false , p) → rec (f p) ; (true , p) → rec (t p) })
  cover (yes f) (no t) = Finite.cover ((false , f) ∷ [])
    (λ { (false , p) → Finite.first (at false p f) ; (true , p) → rec (t p) })
  cover (no f) (yes t) = Finite.cover ((true , t) ∷ [])
    (λ { (false , p) → rec (f p) ; (true , p) → Finite.first (at true p t) })
  cover (yes f) (yes t) = Finite.cover ((false , f) ∷ (true , t) ∷ [])
    (λ { (false , p) → Finite.first (at false p f) ; (true , p) → Finite.later (Finite.first (at true p t)) })

module Current (facts : List Cut.Fact) (home : Bool) (rows : List Row) where
  module Bill = Cut.Cut (Cut.In facts) home
  module VM = Source.Model sig ℕ ℕ (λ k t → Cut.In facts (Bill.src , k , t))
  open VM.Base using (Registry)

  allowed : ℕ → ℕ → VM.M.Paid → Bool → Bool
  allowed c m (k , t , _) b = live rows m (c , k , t) b

  table : Registry
  Registry.Carrier table _ = Bool
  Registry.literal table b = b
  Registry.Permit table c m p = Σ[ b ∈ Bool ] (allowed c m p b ≡ true)
  Registry.read table _ _ _ = fst

  roster : (c m : ℕ) (p : VM.M.Paid) → Finite.Cover (Registry.Permit table c m p)
  roster c m p = FiniteBits.cover (λ b → allowed c m p b ≡ true) (λ b → isSetBool _ _)
    (allowed c m p false ≟ true) (allowed c m p true ≟ true)

  module Run = VM.At table
  module Decision = Finite.Authorized.At sig ℕ VM.M.Paid table (λ _ → _≟_) roster

  module At {Γ} (g : Q.Ground Γ) (s : C.ScopeCode Γ) (v : C.Well s) (ρ : Store.D.Env Γ) where
    T = C.scope s
    V = C.valid s v
    module Check = Parser.At T V
    Original = Bill.Paid (Store.store (Owners.lower-layout g T) ρ)

    -- Each positive decision contains a proof for the actual admitted
    -- source at this paid telescope and current observation table.
    module Closed (f : Query) (typed : Check.Annotated.FamilyOK f) (paid : Original) where
      issued = Check.Reopen.family f typed
      η = invEq (Bill.paid-cut g T ρ) paid
      meaning = Run.family issued ρ η Bill.src tt*
      evaluate : Dec meaning
      evaluate = Decision.decide (S.map-family (VM.read-at ρ η) issued) Bill.src tt*

    data Result (f : Query) : Type where
      malformed-subject : (Check.Annotated.FamilyOK f → Cubical.Data.Empty.Base.⊥) → Result f
      unpaid : (Original → Cubical.Data.Empty.Base.⊥) → Result f
      decided : (typed : Check.Annotated.FamilyOK f) (paid : Original) →
        Dec (Closed.meaning f typed paid) → Result f

    check : (f : Query) → Result f
    check f with Check.Receive.family f
    ... | no bad = malformed-subject bad
    ... | yes typed with SourceCut.Table.pay facts home (Store.store (Owners.lower-layout g T) ρ)
    ...   | no missing = unpaid missing
    ...   | yes paid = decided typed paid (Closed.evaluate f typed paid)

    -- Finite statuses are a display of the richer Result above.
    status : (f : Query) → ℕ
    status f with check f
    ... | malformed-subject _ = 2
    ... | unpaid _ = 3
    ... | decided _ _ (no _) = 4
    ... | decided _ _ (yes _) = 5

  open-status : ∀ {Γ} → Q.Ground Γ → List W.RawForm → List ℕ → Query → ℕ
  open-status {Γ} g decls vals f with Decl.scopeAt Γ decls
  ... | no _ = 0
  ... | yes (s , _ , v) with Native.read-world g (rev vals)
  ...   | nothing = 1
  ...   | just (Native.world ρ) = At.status g s v ρ f
