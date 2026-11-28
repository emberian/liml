{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxCompositePrefix where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv; compIso)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Sigma.Properties using (Σ-cong-iso-snd)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (tt*)
import ResidentProtocol as RP
import RelationalPlay
import HandlerFrontier as HF
import ConversionSyntaxReplayPrefix as Prefix
import ConversionSyntaxCompositeBridge as Composite

module Chain {w₀ c₀ r₀ w₁ c₁ r₁ w₂ c₂ r₂ e₀ e₁}
  (S : RP.Signature w₀ c₀ r₀) (T : RP.Signature w₁ c₁ r₁) (U : RP.Signature w₂ c₂ r₂)
  (B : RelationalPlay.Between.Bridge S T e₀) (C : RelationalPlay.Between.Bridge T U e₁) where
  private
    module K = Composite.Chain S T U B C using (bridge; via-answer)
    module B₀ = RelationalPlay.Between.Bridge B using (WorldR)
    module B₁ = RelationalPlay.Between.Bridge C using (WorldR)
  module LC = HF.Checkpoints S using (Trace; after)
  module MC = HF.Checkpoints T using (Trace; after)
  module RC = HF.Checkpoints U using (Trace; after)

  module Results {a₀ a₁ a₂ v₀ v₁} {A : RP.Signature.World S → Type a₀} {D : RP.Signature.World T → Type a₁} {E : RP.Signature.World U → Type a₂}
    (V01 : ∀ {x y} → B₀.WorldR x y → A x → D y → Type v₀)
    (V12 : ∀ {y z} → B₁.WorldR y z → D y → E z → Type v₁) where
    private
      module F = Composite.Chain.Results S T U B C {A = A} {D = D} {E = E} V01 V12 using
        (ValueR; fuse; view; ret-view; call-view)
      module R01 = RelationalPlay.Between.Lifted S T B {A = A} {D = D} V01 using (ProgramR; retR; callR)
      module R12 = RelationalPlay.Between.Lifted T U C {A = D} {D = E} V12 using (ProgramR)
    module P01 = Prefix.Between.Lifted S T B {A = A} {D = D} V01 using (PrefixR; cutR; residualR)
    module P12 = Prefix.Between.Lifted T U C {A = D} {D = E} V12 using (PrefixR; cutR; residualR)
    module P02 = Prefix.Between.Lifted S U K.bridge {A = A} {D = E} F.ValueR using (PrefixR; cutR; residualR)

    -- Both staged witnesses must use this *same* middle prefix, including its
    -- response at each request. A cut can be observed before any run returns.
    Parts : ∀ {x y z s t p q r} (n : ℕ)
      (d : R01.ProgramR {x} {y} s p q) (e : R12.ProgramR {y} {z} t q r) →
      LC.Trace n p → RC.Trace n r → Type (ℓ-max r₁ (ℓ-max e₀ e₁))
    Parts {q = q} n d e α γ = Σ[ β ∈ MC.Trace n q ] (P01.PrefixR n d α β × P12.PrefixR n e β γ)

    trace-iso : ∀ {x y z s t p q r} (n : ℕ)
      (d : R01.ProgramR {x} {y} s p q) (e : R12.ProgramR {y} {z} t q r)
      (α : LC.Trace n p) (γ : RC.Trace n r) → Iso (P02.PrefixR n (F.fuse d e) α γ) (Parts n d e α γ)
    trace-iso zero d e α γ = iso (λ _ → tt* , tt* , tt*) (λ _ → tt*) (λ _ → refl) (λ _ → refl)
    trace-iso (suc n) (R01.retR _) e with F.view e
    ... | F.ret-view _ = λ _ _ → iso (λ _ → tt* , tt* , tt*) (λ _ → tt*) (λ _ → refl) (λ _ → refl)
    trace-iso (suc n) (R01.callR _ k) e (a , α) with F.view e
    ... | F.call-view _ l = λ { (c , γ) →
      compIso (Σ-cong-iso-snd (λ { (K.via-answer b s t) → trace-iso n (k a b s) (l b c t) α γ }))
        (iso (λ { ((K.via-answer b s t) , β , left , right) → (b , β) , (s , left) , t , right })
             (λ { ((b , β) , (s , left) , t , right) → K.via-answer b s t , β , left , right })
             (λ _ → refl) (λ _ → refl)) }

    split : ∀ {x y z s t p q r} (n : ℕ)
      (d : R01.ProgramR {x} {y} s p q) (e : R12.ProgramR {y} {z} t q r)
      (α : LC.Trace n p) (γ : RC.Trace n r) → P02.PrefixR n (F.fuse d e) α γ → Parts n d e α γ
    split n d e α γ = Iso.fun (trace-iso n d e α γ)

    join : ∀ {x y z s t p q r} (n : ℕ)
      (d : R01.ProgramR {x} {y} s p q) (e : R12.ProgramR {y} {z} t q r)
      (α : LC.Trace n p) (γ : RC.Trace n r) → Parts n d e α γ → P02.PrefixR n (F.fuse d e) α γ
    join n d e α γ = Iso.inv (trace-iso n d e α γ)

    split-join : ∀ {x y z s t p q r} (n : ℕ)
      (d : R01.ProgramR {x} {y} s p q) (e : R12.ProgramR {y} {z} t q r)
      (α : LC.Trace n p) (γ : RC.Trace n r) (h : Parts n d e α γ) → split n d e α γ (join n d e α γ h) ≡ h
    split-join n d e α γ = Iso.rightInv (trace-iso n d e α γ)

    join-split : ∀ {x y z s t p q r} (n : ℕ)
      (d : R01.ProgramR {x} {y} s p q) (e : R12.ProgramR {y} {z} t q r)
      (α : LC.Trace n p) (γ : RC.Trace n r) (h : P02.PrefixR n (F.fuse d e) α γ) →
      join n d e α γ (split n d e α γ h) ≡ h
    join-split n d e α γ = Iso.leftInv (trace-iso n d e α γ)

    factor : ∀ {x y z s t p q r} (n : ℕ)
      (d : R01.ProgramR {x} {y} s p q) (e : R12.ProgramR {y} {z} t q r)
      (α : LC.Trace n p) (γ : RC.Trace n r) → P02.PrefixR n (F.fuse d e) α γ ≃ Parts n d e α γ
    factor n d e α γ = isoToEquiv (trace-iso n d e α γ)

