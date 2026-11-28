{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxCompositePrefixAssocInstall where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma.Base using (_×_)
import ResidentProtocol as RP
import RelationalPlay as Rel
import HandlerFrontier as HF
import ConversionSyntaxReplayPrefix as Prefix
import ConversionSyntaxCompositeBridge as Composite
import ConversionSyntaxCompositePrefix as Split
import ConversionSyntaxCompositePrefixAssocSpine as Spine

-- Each stage fixes the program whose captures occur at an archive boundary.
record Stage (ℓ : Level) : Type (ℓ-suc ℓ) where
  constructor stage
  field
    signature : RP.Signature ℓ ℓ ℓ
    Result : RP.Signature.World signature → Type ℓ
    start : RP.Signature.World signature
    program : RP.Protocol.Program signature Result start
open Stage

record Link {ℓ} (X Y : Stage ℓ) : Type (ℓ-suc ℓ) where
  constructor link
  field
    bridge : Rel.Between.Bridge (signature X) (signature Y) ℓ
    ValueR : ∀ {x y} → Rel.Between.Bridge.WorldR bridge x y → Result X x → Result Y y → Type ℓ
    cut : Rel.Between.Bridge.WorldR bridge (start X) (start Y)
    related : Rel.Between.Lifted.ProgramR (signature X) (signature Y) bridge
      {A = Result X} {D = Result Y} ValueR cut (program X) (program Y)
open Link

Capture : ∀ {ℓ} → ℕ → Stage ℓ → Type ℓ
Capture n X = HF.Checkpoints.Trace (signature X) n (program X)

Witness : ∀ {ℓ} (n : ℕ) {X Y : Stage ℓ} → Link X Y → Capture n X → Capture n Y → Type ℓ
Witness n {X} {Y} f = Prefix.Between.Lifted.PrefixR (signature X) (signature Y) (bridge f)
  {A = Result X} {D = Result Y} (ValueR f) n (related f)

private
  module Pair {ℓ} {X Y Z : Stage ℓ} (f : Link X Y) (g : Link Y Z) where
    private
      module C = Composite.Chain (signature X) (signature Y) (signature Z)
        (bridge f) (bridge g) using (bridge; through)
      module F = Composite.Chain.Results (signature X) (signature Y) (signature Z)
        (bridge f) (bridge g) {A = Result X} {D = Result Y} {E = Result Z}
        (ValueR f) (ValueR g) using (ValueR; fuse)
      module P = Split.Chain.Results (signature X) (signature Y) (signature Z)
        (bridge f) (bridge g) {A = Result X} {D = Result Y} {E = Result Z}
        (ValueR f) (ValueR g) using (factor)

    composite : Link X Z
    composite = link C.bridge F.ValueR (C.through (start Y) (cut f) (cut g))
      (F.fuse (related f) (related g))

    split : (n : ℕ) (α : Capture n X) (γ : Capture n Z) →
      Witness n composite α γ ≃ (Σ[ β ∈ Capture n Y ] (Witness n f α β × Witness n g β γ))
    split n = P.factor n (related f) (related g)

compose : ∀ {ℓ} {X Y Z : Stage ℓ} → Link X Y → Link Y Z → Link X Z
compose = Pair.composite

factor : ∀ {ℓ} (n : ℕ) {X Y Z : Stage ℓ} (f : Link X Y) (g : Link Y Z)
  (α : Capture n X) (γ : Capture n Z) →
  Witness n (compose f g) α γ ≃ (Σ[ β ∈ Capture n Y ] (Witness n f α β × Witness n g β γ))
factor n f g = Pair.split f g n

module Cuts {ℓ : Level} (n : ℕ) = Spine.Archives (Stage ℓ) (Capture n) Link (Witness n) compose (factor n)
