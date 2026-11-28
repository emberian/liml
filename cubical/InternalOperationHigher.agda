{-# OPTIONS --cubical --safe --guardedness #-}
module InternalOperationHigher where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq)
open import Cubical.Foundations.HLevels using (isSetRetract)
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Bool using (Bool; true; false; not; not≢const)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Data.Int.Base using (ℤ)
import Cubical.HITs.S1.Base as Circle
import PureLambdaNormal as L
import InternalOperationCode as C
import InternalOperationResident as Resident
import ScopedOperation as O

-- Keep the same stored key, both interface families, the return program
-- and its equality obligation as the dynamically selected resident.
module M = Resident.Example
Γ = L.∅ L.▻ L.key
Raw = C.OpCode M.E Γ
Normal = C.NormalCode M.E Γ

operation-code : C.Chart → Raw
operation-code c = C.fields C.scalar C.scalar (C.Shape.successor (M.spec true))
  (C.both (C.equal (L.var L.vz) (L.var (L.vs (L.vs (L.vs (L.vs L.vz)))))) (C.badge c))

-- This is the very descriptor emitted by the resident program at origin.
source-at-origin : operation-code C.origin ≡ (M.spec true)
source-at-origin = refl

δ : Bool → M.M.D.Env Γ
δ k = M.M.D.extend M.M.empty-environment k

capture : Bool → Raw → M.M.Descriptor
capture k code = M.M.captured Γ code (δ k)

capture-at-origin : ∀ k → capture k (operation-code C.origin) ≡ M.captured-key true k
capture-at-origin k = refl

raw-turn : (M.spec true) ≡ (M.spec true)
raw-turn = cong operation-code C.turn

normal-turn : C.normalize (M.spec true) ≡ C.normalize (M.spec true)
normal-turn = cong C.normalize raw-turn

-- Reading the rightmost badge gives a global syntax observer. The
-- circle-valued observer splits the chosen circle of descriptors, so the
-- descriptor route remembers the integer winding, even though a receipt
-- below observes only the flip of its badge.
chart-of : ∀ {s} {T : C.Terms s} {E Γ} → C.Law T E Γ → C.Chart
chart-of C.allow = C.origin
chart-of C.deny = C.origin
chart-of (C.ground _ _) = C.origin
chart-of (C.equal _ _) = C.origin
chart-of (C.follows _) = C.origin
chart-of (C.badge c) = c
chart-of (C.both _ k) = chart-of k
chart-of (C.either _ k) = chart-of k
chart-of (C.foreign _) = C.origin

circle : C.Chart → Circle.S¹
circle C.origin = Circle.base
circle (C.turn i) = Circle.loop i

chart : Circle.S¹ → C.Chart
chart Circle.base = C.origin
chart (Circle.loop i) = C.turn i

read-clock : ∀ {s} {T : C.Terms s} {E Γ} → C.Shape T E Γ → Circle.S¹
read-clock c = circle (chart-of (C.Shape.contract c))

module Winding {ℓ} {A : Type ℓ} (write : Circle.S¹ → A) (read : A → Circle.S¹)
  (section : (x : Circle.S¹) → read (write x) ≡ x) where
  turns : ℤ → write Circle.base ≡ write Circle.base
  turns n = cong write (Circle.intLoop n)

  -- The correcting ends matter for an arbitrary section.
  count : write Circle.base ≡ write Circle.base → ℤ
  count p = Circle.winding (sym (section Circle.base) ∙∙ cong read p ∙∙ section Circle.base)

  count-turns : (n : ℤ) → count (turns n) ≡ n
  count-turns n = cong Circle.winding
    ((λ i → (λ k → section Circle.base (i ∨ ~ k)) ∙∙
             (λ h → section (Circle.intLoop n h) i) ∙∙
             (λ k → section Circle.base (i ∨ k)))
      ∙ (λ i → doubleCompPath-filler refl (Circle.intLoop n) refl (~ i)))
    ∙ Circle.windingℤLoop n

private
  round : (x : Circle.S¹) → circle (chart x) ≡ x
  round Circle.base = refl
  round (Circle.loop i) = refl

module SourceWinding = Winding (λ x → operation-code (chart x)) read-clock round
module NormalWinding = Winding (λ x → C.normalize (operation-code (chart x))) read-clock round

module DN = M.M.Decode.With {T = L.Nf} (λ n → M.M.D.eval (L.embed n))

-- Application packages range over the actual supplied argument, reply,
-- endpoint path and legal witness. Their fixed indices are the call cut
-- and the cut where the body really returned.
Application : O.Operation Bool → Bool → Bool → Type
Application op w z = Σ (O.Operation.Arg op w) λ a → O.atEnd op w a z

raw-app : Bool → Raw → Type
raw-app k c = Application (M.M.operation (capture k c)) false k

normal-app : Bool → Normal → Type
normal-app k c = Application (DN.operation c (δ k)) false k

-- A moving receipt over the code line. Only the badge inhabits a changing
-- fiber. All other fields, including both the clock and equality proof,
-- remain visible in the application package.
raw-receipt : (k : Bool) (c : C.Chart) → C.Orientation c → raw-app k (operation-code c)
raw-receipt k c b = (false , tt*) , (true , tt*) , refl , refl , lift b

normal-receipt : (k : Bool) (c : C.Chart) → C.Orientation c → normal-app k (C.normalize (operation-code c))
normal-receipt k c b = (false , tt*) , (true , tt*) , refl , refl , lift b

raw-flip : (k b : Bool) →
  subst (raw-app k) raw-turn (raw-receipt k C.origin b) ≡ raw-receipt k C.origin (not b)
raw-flip k b = fromPathP (λ i → raw-receipt k (C.turn i) (subst-filler C.Orientation C.turn b i))
            ∙ cong (raw-receipt k C.origin) (C.flips b)

normal-flip : (k b : Bool) →
  subst (normal-app k) normal-turn (normal-receipt k C.origin b) ≡ normal-receipt k C.origin (not b)
normal-flip k b = fromPathP (λ i → normal-receipt k (C.turn i) (subst-filler C.Orientation C.turn b i))
               ∙ cong (normal-receipt k C.origin) (C.flips b)

-- Obligation evidence in the *resident's own* second primitive answer
-- has the same action. The source provides a receipt in this fiber for
-- either orientation.
returned : (k b : Bool) →
  _≡_ {A = M.M.Receipt k}
    (capture k (M.spec true) , false , raw-receipt k C.origin b)
    (M.result k true (true , lift b))
returned k b = refl

private
  tag : ∀ {k} → raw-app k (M.spec true) → Bool
  tag packet = lower (snd (snd (snd (snd packet))))

  normal-tag : ∀ {k} → normal-app k (C.normalize (M.spec true)) → Bool
  normal-tag packet = lower (snd (snd (snd (snd packet))))

  transport-trivial : ∀ {ℓ j} {A : Type ℓ} (B : A → Type j) {x : A} (p : x ≡ x) (b : B x) →
    p ≡ refl → subst B p b ≡ b
  transport-trivial B p b null = cong (λ q → subst B q b) null ∙ substRefl {B = B} b

raw-turn-visible : raw-turn ≡ refl → ⊥
raw-turn-visible null = not≢const true (cong (tag {false})
  (sym (raw-flip false true) ∙ transport-trivial (raw-app false) raw-turn (raw-receipt false C.origin true) null))

normal-turn-visible : normal-turn ≡ refl → ⊥
normal-turn-visible null = not≢const true (cong (normal-tag {false})
  (sym (normal-flip false true) ∙ transport-trivial (normal-app false) normal-turn (normal-receipt false C.origin true) null))

-- Any set-valued code identifies every loop with the constant path. A
-- family represented over that set therefore has trivial loop action, even
-- when its reconstruction uses univalence and its fibers are higher types.
module SetCoding {ℓ j} {A : Type ℓ} (SetCode : Type j) (set : isSet SetCode) (encode : A → SetCode) where
  fixed : ∀ {m n} (B : A → Type m) (D : SetCode → Type n) (recover : ∀ a → B a ≃ D (encode a))
    {x : A} (p : x ≡ x) (b : B x) → subst B p b ≡ b
  fixed B D recover {x} p b =
    sym (retEq e moved) ∙ cong (invEq e) (sym natural ∙ trivial) ∙ retEq e b
    where
    e = recover x
    moved = subst B p b
    natural = substCommSlice B (λ a → D (encode a)) (λ a → fst (recover a)) p b
    trivial = transport-trivial D (cong encode p) (fst e b) (set _ _ _ refl)

  no-split : (bad : isSet A → ⊥) (readback : SetCode → A) → ((a : A) → readback (encode a) ≡ a) → ⊥
  no-split bad readback round = bad (isSetRetract encode readback round set)

module RawCodes {j} (SetCode : Type j) (set : isSet SetCode) (encode : Raw → SetCode) where
  module B = SetCoding SetCode set encode

  no-readback : (readback : SetCode → Raw) → ((c : Raw) → readback (encode c) ≡ c) → ⊥
  no-readback = B.no-split (λ s → raw-turn-visible (s _ _ _ refl))

  no-application-model : ∀ {m} (D : SetCode → Type m) → (∀ c → raw-app false c ≃ D (encode c)) → ⊥
  no-application-model D recover = not≢const true (cong (tag {false})
    (sym (raw-flip false true) ∙ B.fixed (raw-app false) D recover raw-turn (raw-receipt false C.origin true)))

module NormalCodes {j} (SetCode : Type j) (set : isSet SetCode) (encode : Normal → SetCode) where
  module B = SetCoding SetCode set encode

  no-readback : (readback : SetCode → Normal) → ((c : Normal) → readback (encode c) ≡ c) → ⊥
  no-readback = B.no-split (λ s → normal-turn-visible (s _ _ _ refl))

  no-application-model : ∀ {m} (D : SetCode → Type m) →
    (∀ c → normal-app false c ≃ D (encode c)) → ⊥
  no-application-model D recover = not≢const true (cong (normal-tag {false})
    (sym (normal-flip false true) ∙ B.fixed (normal-app false) D recover normal-turn (normal-receipt false C.origin true)))
