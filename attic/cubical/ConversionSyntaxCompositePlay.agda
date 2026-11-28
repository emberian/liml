{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxCompositePlay where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv; compIso)
open import Cubical.Data.Sigma.Properties using (Σ-cong-iso-snd)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (tt*)
import ResidentProtocol as RP
import RelationalPlay
import ConversionSyntaxCompositeBridge as Composite

module Chain {w₀ c₀ r₀ w₁ c₁ r₁ w₂ c₂ r₂ e f}
  (S : RP.Signature w₀ c₀ r₀) (T : RP.Signature w₁ c₁ r₁) (U : RP.Signature w₂ c₂ r₂)
  (B : RelationalPlay.Between.Bridge S T e) (C : RelationalPlay.Between.Bridge T U f) where
  module G = Composite.Chain S T U B C using (WorldR; through; via-answer; bridge; bridge-level)
  module BC = RelationalPlay.Between.Bridge B using (WorldR)
  module CD = RelationalPlay.Between.Bridge C using (WorldR)
  module L = RP.Protocol S using (World; Program; Play; end; value)
  module M = RP.Protocol T using (World; Program; Play; end; value)
  module R = RP.Protocol U using (World; Program; Play; end; value)

  module Results {a d k b c} {A : L.World → Type a} {D : M.World → Type d} {E : R.World → Type k}
    (V01 : ∀ {x y} → BC.WorldR x y → A x → D y → Type b)
    (V12 : ∀ {y z} → CD.WorldR y z → D y → E z → Type c) where
    open Composite.Chain.Results S T U B C {A = A} {D = D} {E = E} V01 V12 using
      (ValueR; via-value; fuse; view; ret-view; call-view)
    module R01 = RelationalPlay.Between.Lifted S T B {A = A} {D = D} V01 using (ProgramR; retR; callR; PlayR; endR; valueR)
    module R12 = RelationalPlay.Between.Lifted T U C {A = D} {D = E} V12 using (ProgramR; PlayR; endR; valueR)
    module R02 = RelationalPlay.Between.Lifted S U G.bridge {A = A} {D = E} ValueR using (ProgramR; PlayR; endR; valueR)

    Through : ∀ {x y z s t p q r} (h : R01.ProgramR {x} {y} s p q) (j : R12.ProgramR {y} {z} t q r) → L.Play p → R.Play r → Type (ℓ-max r₁ (ℓ-max e f))
    Through {q = q} h j ρ τ = Σ[ σ ∈ M.Play q ] (R01.PlayR h ρ σ × R12.PlayR j σ τ)

    -- At each call both legs must use the very same middle reply. Its
    -- two comparison witnesses then determine the next pair of comparisons.
    play-iso : ∀ {x y z s t p q r} (h : R01.ProgramR {x} {y} s p q) (j : R12.ProgramR {y} {z} t q r)
      (ρ : L.Play p) (τ : R.Play r) → Iso (R02.PlayR (fuse h j) ρ τ) (Through h j ρ τ)
    play-iso (R01.retR b) j ρ with view j
    ... | ret-view c = λ τ → iso (λ _ → tt* , tt* , tt*) (λ _ → tt*) (λ _ → refl) (λ _ → refl)
    play-iso (R01.callR b k) j (v , ρ) with view j
    ... | call-view c l = λ { (w , τ) →
      compIso (Σ-cong-iso-snd (λ { (G.via-answer u m n) → play-iso (k v u m) (l u w n) ρ τ }))
        (iso (λ { (G.via-answer u m n , σ , left , right) → (u , σ) , (m , left) , n , right })
             (λ { ((u , σ) , (m , left) , n , right) → G.via-answer u m n , σ , left , right })
             (λ _ → refl) (λ _ → refl)) }

    play-equiv : ∀ {x y z s t p q r} (h : R01.ProgramR {x} {y} s p q) (j : R12.ProgramR {y} {z} t q r)
      (ρ : L.Play p) (τ : R.Play r) → R02.PlayR (fuse h j) ρ τ ≃ Through h j ρ τ
    play-equiv h j ρ τ = isoToEquiv (play-iso h j ρ τ)

    Outcome : ∀ {x z} (p : L.Program A x) (r : R.Program E z) → L.Play p → R.Play r → Type (ℓ-max G.bridge-level (ℓ-max d (ℓ-max b c)))
    Outcome p r ρ τ = Σ[ u ∈ G.WorldR (L.end p ρ) (R.end r τ) ] ValueR u (L.value p ρ) (R.value r τ)

    observed : ∀ {x z s′ p r} (h : R02.ProgramR {x} {z} s′ p r) (ρ : L.Play p) (τ : R.Play r) → R02.PlayR h ρ τ → Outcome p r ρ τ
    observed h ρ τ e = R02.endR {d = h} {ρ = ρ} {τ = τ} e , R02.valueR {d = h} {ρ = ρ} {τ = τ} e

    through-outcome : ∀ {x y z s t p q r} (h : R01.ProgramR {x} {y} s p q) (j : R12.ProgramR {y} {z} t q r) (ρ : L.Play p) (τ : R.Play r)
      → Through h j ρ τ → Outcome p r ρ τ
    through-outcome {q = q} h j ρ τ (σ , left , right) =
      G.through (M.end q σ) (R01.endR {d = h} {ρ = ρ} {τ = σ} left) (R12.endR {d = j} {ρ = σ} {τ = τ} right) ,
      via-value (M.value q σ) (R01.valueR {d = h} {ρ = ρ} {τ = σ} left) (R12.valueR {d = j} {ρ = σ} {τ = τ} right)
