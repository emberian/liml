{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGuardedPatchCheck where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Sigma.Base using (_×_)
import GenerativeGuardedCertificate as Cert
open Cert using (Code; Reply; Issue; ok; blocked; in-case; unavailable; in-left; in-right; in-pick; wrong-shape)
import GenerativeGuardedPatch as Patch

private
  data Decision (A : Type) : Type where
    proved : A → Decision A
    refused : Issue → (A → ⊥) → Decision A

  reply : ∀ {A} → Decision A → Reply A
  reply (proved x) = ok x
  reply (refused e _) = blocked e

  passes : ∀ {A} → Reply A → Bool
  passes (ok _) = true
  passes (blocked _) = false

  justified : ∀ {A} (d : Decision A) → A → passes (reply d) ≡ true
  justified (proved _) _ = refl
  justified (refused _ bad) h = Cubical.Data.Empty.Base.rec (bad h)

  record Obligation : Type₁ where
    constructor checking
    field
      Claim : Type
      decide : Decision Claim
  open Obligation

  Returned : ∀ {A : Type} → Reply A → Type
  Returned {A} r = Σ[ h ∈ A ] r ≡ ok h

  -- A successful verification ties the body proof to this exact code,
  -- even if the source family has other, distinguishable witnesses.
  capture : ∀ {A} (r : Reply A) → Decision (Returned r)
  capture (ok h) = proved (h , refl)
  capture (blocked e) = refused e (λ { (_ , q) → false≢true (cong passes q) })

  leaf : ∀ {A} (r : Reply A) → Obligation
  leaf r = checking (Returned r) (capture r)

  mark : ∀ {A} → (Issue → Issue) → Decision A → Decision A
  mark _ (proved x) = proved x
  mark tag (refused e bad) = refused (tag e) bad

  child : (Issue → Issue) → Obligation → Obligation
  child tag q = checking (Claim q) (mark tag (decide q))

  gate : ∀ {A} (enabled bit : Bool) → (Issue → Issue) → Decision A → Decision ((enabled ≡ true) × A)
  gate false bit _ _ = refused (unavailable bit) (λ h → false≢true (fst h))
  gate true _ _ (proved h) = proved (refl , h)
  gate true _ tag (refused e bad) = refused (tag e) (λ h → bad (snd h))

  enter : (enabled bit : Bool) → (Issue → Issue) → Obligation → Obligation
  enter enabled bit tag q = checking ((enabled ≡ true) × Claim q) (gate enabled bit tag (decide q))

module At (Addr Cut Subject : Type) (live : Cut → Addr → Subject → Bool → Bool) where
  module Proof = Cert.At Addr Cut Subject live
  module S = Proof.S
  module M = Proof.M

  private
    -- Every observation on the path adds its current grant and binds the
    -- granted output in the dependent environment at the next node.
    focus : ∀ {Ω} → S.Family Subject Ω → Cut → M.Values Ω → Patch.Lens → Code → Obligation
    focus (S.each m p f) c ξ (Patch.lo _) x =
      enter (live c m p false) false (in-case false) (leaf (Proof.reopen f c (false , ξ) x))
    focus (S.each m p f) c ξ (Patch.hi _) x =
      enter (live c m p true) true (in-case true) (leaf (Proof.reopen f c (true , ξ) x))
    focus (S.both a b) c ξ (Patch.west l _) x = child in-left (focus a c ξ l x)
    focus (S.both a b) c ξ (Patch.east _ l) x = child in-right (focus b c ξ l x)
    focus (S.ask m p f) c ξ (Patch.picked v l) x =
      enter (live c m p v) v (in-pick v) (focus f c (v , ξ) l x)
    focus (S.each m p f) c ξ (Patch.in-lo l _) x =
      enter (live c m p false) false (in-case false) (focus f c (false , ξ) l x)
    focus (S.each m p f) c ξ (Patch.in-hi _ l) x =
      enter (live c m p true) true (in-case true) (focus f c (true , ξ) l x)
    focus _ _ _ _ _ = checking ⊥ (refused wrong-shape (λ h → h))

  Warrant : ∀ {Ω} → S.Family Subject Ω → Cut → M.Values Ω → Patch.Lens → Code → Type
  Warrant f c ξ l x = Claim (focus f c ξ l x)

  verify : ∀ {Ω} (f : S.Family Subject Ω) c ξ l x → Reply (Warrant f c ξ l x)
  verify f c ξ l x = reply (decide (focus f c ξ l x))

  complete : ∀ {Ω} (f : S.Family Subject Ω) c ξ l x → Warrant f c ξ l x → passes (verify f c ξ l x) ≡ true
  complete f c ξ l x = justified (decide (focus f c ξ l x))

  -- A blocked reply refutes this piece at this location independently
  -- of any remaining holes in its siblings.
  refuted : ∀ {Ω} (f : S.Family Subject Ω) c ξ l x e →
    verify f c ξ l x ≡ blocked e → Warrant f c ξ l x → ⊥
  refuted f c ξ l x e failed h = false≢true (sym (cong passes failed) ∙ complete f c ξ l x h)
