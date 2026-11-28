{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxCompositePrefixAssoc where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; secEq; equiv-proof)
open import Cubical.Data.Nat.Base using (ℕ)
import ResidentProtocol as RP
import RelationalPlay as Rel
import HandlerFrontier as HF
import ConversionSyntaxCompositeBridge as Comp
import ConversionSyntaxCompositePrefix as Cut
import ConversionSyntaxReplayPrefix as Pre
import ConversionSyntaxCompositePrefixAssocFlat as Hist

private
  domain : ∀ {u v} {A : Type u} {B : Type v} → A ≃ B → Type u
  domain {A = A} _ = A

module Chain {w₀ c₀ r₀ w₁ c₁ r₁ w₂ c₂ r₂ w₃ c₃ r₃ s t u}
  (S : RP.Signature w₀ c₀ r₀) (T : RP.Signature w₁ c₁ r₁)
  (U : RP.Signature w₂ c₂ r₂) (V : RP.Signature w₃ c₃ r₃)
  (B : Rel.Between.Bridge S T s) (C : Rel.Between.Bridge T U t) (K : Rel.Between.Bridge U V u) where
  private
    module BC = Comp.Chain S T U B C using (bridge)
    module CK = Comp.Chain T U V C K using (bridge)

  module Results {a₀ a₁ a₂ a₃ v₀ v₁ v₂}
    {A₀ : RP.Signature.World S → Type a₀} {A₁ : RP.Signature.World T → Type a₁}
    {A₂ : RP.Signature.World U → Type a₂} {A₃ : RP.Signature.World V → Type a₃}
    (V01 : ∀ {x y} → Rel.Between.Bridge.WorldR B x y → A₀ x → A₁ y → Type v₀)
    (V12 : ∀ {y z} → Rel.Between.Bridge.WorldR C y z → A₁ y → A₂ z → Type v₁)
    (V23 : ∀ {z w} → Rel.Between.Bridge.WorldR K z w → A₂ z → A₃ w → Type v₂) where
    private
      module B01 = Rel.Between.Lifted S T B {A = A₀} {D = A₁} V01 using (ProgramR)
      module B12 = Rel.Between.Lifted T U C {A = A₁} {D = A₂} V12 using (ProgramR)
      module B23 = Rel.Between.Lifted U V K {A = A₂} {D = A₃} V23 using (ProgramR)
      module F02 = Comp.Chain.Results S T U B C {A = A₀} {D = A₁} {E = A₂} V01 V12 using (ValueR; fuse)
      module F13 = Comp.Chain.Results T U V C K {A = A₁} {D = A₂} {E = A₃} V12 V23 using (ValueR; fuse)
      module P01 = Pre.Between.Lifted S T B {A = A₀} {D = A₁} V01 using (PrefixR)
      module P12 = Pre.Between.Lifted T U C {A = A₁} {D = A₂} V12 using (PrefixR)
      module P23 = Pre.Between.Lifted U V K {A = A₂} {D = A₃} V23 using (PrefixR)
      module InnerL = Cut.Chain.Results S T U B C {A = A₀} {D = A₁} {E = A₂} V01 V12 using (factor)
      module InnerR = Cut.Chain.Results T U V C K {A = A₁} {D = A₂} {E = A₃} V12 V23 using (factor)
      module OuterL = Cut.Chain.Results S U V BC.bridge K {A = A₀} {D = A₂} {E = A₃} F02.ValueR V23 using (factor)
      module OuterR = Cut.Chain.Results S T V B CK.bridge {A = A₀} {D = A₁} {E = A₃} V01 F13.ValueR using (factor)

    module At {x y z w b c k p q r l}
      (d : B01.ProgramR {x} {y} b p q) (e : B12.ProgramR {y} {z} c q r) (f : B23.ProgramR {z} {w} k r l)
      (n : ℕ) (α : HF.Checkpoints.Trace S n p) (δ : HF.Checkpoints.Trace V n l) where
      private
        module H = Hist.History (HF.Checkpoints.Trace T n q) (HF.Checkpoints.Trace U n r)
          (P01.PrefixR n d α) (P12.PrefixR n e) (λ γ → P23.PrefixR n f γ δ)
          using (Flat; from-left; from-right)
        outerL = OuterL.factor {x = x} {y = z} {z = w} {p = p} {q = r} {r = l} n (F02.fuse d e) f α δ
        outerR = OuterR.factor {x = x} {y = y} {z = w} {p = p} {q = q} {r = l} n d (F13.fuse e f) α δ

      Flat = H.Flat
      Left = domain outerL
      Right = domain outerR

      left-flat : Left ≃ Flat
      left-flat = H.from-left {L = Left} outerL (λ γ → InnerL.factor {p = p} {q = q} {r = r} n d e α γ)

      right-flat : Right ≃ Flat
      right-flat = H.from-right {A = Right} outerR (λ β → InnerR.factor {p = q} {q = r} {r = l} n e f β δ)

      -- Reassociation uses actual prefixes of both middle residents. The
      -- path in Flat also relates all three original witnesses at these cuts.
      associate : Left ≃ Right
      associate = left-flat ∙ₑ invEquiv right-flat

      preserves : (h : Left) → right-flat .fst (associate .fst h) ≡ left-flat .fst h
      preserves h = secEq right-flat (left-flat .fst h)

      preserving-choice : (h : Left) →
        isContr (Σ[ h′ ∈ Right ] (right-flat .fst h′ ≡ left-flat .fst h))
      preserving-choice h = right-flat .snd .equiv-proof (left-flat .fst h)

      -- A predicate may mention either intermediate receipt or the witnesses
      -- that relate them. Carry its value at the very path recovered above.
      carry : ∀ {v} (Q : Flat → Type v) (h : Left) →
        Q (left-flat .fst h) → Q (right-flat .fst (associate .fst h))
      carry Q h = subst Q (sym (preserves h))

      -- Recover the entries with the two actual binary factorizations.
      read-left : (h : Left) → left-flat .fst h ≡
        (let γ , both , last = outerL .fst h
             β , first , middle = InnerL.factor n d e α γ .fst both
         in β , γ , first , middle , last)
      read-left _ = refl

      read-right : (h : Right) → right-flat .fst h ≡
        (let β , first , both = outerR .fst h
             γ , middle , last = InnerR.factor n e f β δ .fst both
         in β , γ , first , middle , last)
      read-right _ = refl
