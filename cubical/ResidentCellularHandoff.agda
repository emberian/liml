{-# OPTIONS --cubical --safe --guardedness #-}
module ResidentCellularHandoff where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; fiber; invEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool using (Bool; false; true; true≢false; isSetBool)
open import Cubical.Data.Empty.Base using (⊥; rec)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
import ResidentCellularSignature as Signature
import ResidentCellularInterchange as Interchange
import TypedHandoff as Handoff
import TwoPort as Ports

module Src = Signature.Language Unit (λ _ _ → ⊥)
module L = Src.L
module B = Src.Base

Permission : Bool → Type
Permission false = ⊥
Permission true = Unit
module S = Src.Model Bool Permission (λ x _ → x) (λ _ → false) (λ _ _ ())

-- The source has one free name. Its value supplies the parameter type
-- for the *new face*, so the same sealed declaration asks different
-- naturality questions after two runs of the handoff.
Γ = L.names L.empty
vertices = L.name Γ
V = Γ L.▻ vertices
steps = L.bool V

side : ∀ {a} → Bool → L.Tm (V L.▻ a) (L.pull steps L.weaken)
side b = L.inst (L.bit b) L.weaken

original : B.Declaration Γ
original = B.present vertices steps (L.reply (L.atom tt))
  (side true) (side true) (side false) (side false)

patch : Src.Patch original
patch = Src.faces (L.reply (L.at L.last L.weaken)) (side true) (side true) (side false) (side false)

module At (k : Bool) where
  module A = S.At (B.publish original) (tt* , k)
  module Cut = A.Change Src.start patch
  module Policy = Cut.For (λ _ → Type)

  old : Policy.Saved
  old (v , z) = atVertex z
    where
    module O = A.Over.Build v Src.start
    atVertex : O.Space → Type
    atVertex O.point = Interchange.Address
    atVertex (O.step (lift true) i) = Interchange.p i
    atVertex (O.step (lift false) i) = Interchange.q i
    atVertex (O.face () i j)

  Reopen = fiber Policy.restrict old

-- All potential repairs disappear over a new face if its actions
-- disagree. With an empty face-parameter type the repair is unique.
exact-repairs : (k : Bool) → At.Policy.Repairs k (At.old k) ≃ (k ≡ false)
exact-repairs false = isoToEquiv (iso (λ _ → refl) (λ _ v ())
  (λ h → isSetBool _ _ _ h) (λ h → funExt (λ v → funExt (λ ()))))
exact-repairs true = isoToEquiv (iso (λ h → rec (deny h)) (λ h → rec (true≢false h))
  (λ h → rec (true≢false h)) (λ h → rec (deny h)))
  where
  deny : At.Policy.Repairs true (At.old true) → ⊥
  deny h = Interchange.incompatible (h false tt)

exact : (k : Bool) → At.Reopen k ≃ (k ≡ false)
exact k = At.Policy.obligations k (At.old k) ∙ₑ exact-repairs k

-- A fixed warrant and reply return through the actual archived clock
-- path. The resident’s read-back bit is the free name in the declaration.
Clock = Ports.standard ≡ Ports.standard
open-after : Clock → Type₁
open-after path = At.Reopen (Handoff.readReply path false false)

criterion : (path : Clock) → open-after path ≃ (Handoff.readReply path false false ≡ false)
criterion path = exact (Handoff.readReply path false false)

stationary : open-after refl
stationary = invEq (criterion refl) (Handoff.reply-stationary false false)

swapped : open-after Ports.swap → ⊥
swapped h = true≢false (sym (Handoff.reply-swapped false false) ∙ fst (criterion Ports.swap) h)
