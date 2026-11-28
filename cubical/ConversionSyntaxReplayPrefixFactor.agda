{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxReplayPrefixFactor where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-snd; Σ-assoc-≃)
open import Cubical.Foundations.Equiv using (_≃_; invEquiv; _∙ₑ_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import ResidentProtocol as RP
import RelationalPlay
import HandlerFrontier

import ConversionSyntaxReplayPrefix as Prefix

module Sample {w c r} (S : RP.Signature w c r) where
  module P = RP.Protocol S
  module C = HandlerFrontier.Checkpoints S

  take : ∀ {a x} {A : P.World → Type a} (n : ℕ) (p : P.Program A x) →
         P.Play p → C.Trace n p
  take zero p ρ = tt*
  take (suc n) (P.ret v) ρ = tt*
  take (suc n) (P.call o k) (v , ρ) = v , take n (k v) ρ

  rest : ∀ {a x} {A : P.World → Type a} (n : ℕ) (p : P.Program A x) (ρ : P.Play p) →
         P.Play (snd (C.after n p (take n p ρ)))
  rest zero p ρ = ρ
  rest (suc n) (P.ret v) ρ = ρ
  rest (suc n) (P.call o k) (v , ρ) = rest n (k v) ρ

  Pieces : ∀ {a x} {A : P.World → Type a} (n : ℕ) (p : P.Program A x) → Type r
  Pieces n p = Σ[ α ∈ C.Trace n p ] P.Play (snd (C.after n p α))

  pack : ∀ {a x} {A : P.World → Type a} (n : ℕ) (p : P.Program A x) → P.Play p → Pieces n p
  pack n p ρ = take n p ρ , rest n p ρ

  join : ∀ {a x} {A : P.World → Type a} (n : ℕ) (p : P.Program A x) → Pieces n p → P.Play p
  join zero p (_ , ρ) = ρ
  join (suc n) (P.ret v) (_ , ρ) = ρ
  join (suc n) (P.call o k) ((v , α) , ρ) = v , join n (k v) (α , ρ)

  private
    pack-join : ∀ {a x} {A : P.World → Type a} (n : ℕ) (p : P.Program A x) (z : Pieces n p) →
                pack n p (join n p z) ≡ z
    pack-join zero p z = refl
    pack-join (suc n) (P.ret v) z = refl
    pack-join (suc n) (P.call o k) ((v , α) , ρ) i =
      let h = pack-join n (k v) (α , ρ) i in (v , fst h) , snd h

    join-pack : ∀ {a x} {A : P.World → Type a} (n : ℕ) (p : P.Program A x) (ρ : P.Play p) →
                join n p (pack n p ρ) ≡ ρ
    join-pack zero p ρ = refl
    join-pack (suc n) (P.ret v) ρ = refl
    join-pack (suc n) (P.call o k) (v , ρ) i = v , join-pack n (k v) ρ i

  split : ∀ {a x} {A : P.World → Type a} (n : ℕ) (p : P.Program A x) → P.Play p ≃ Pieces n p
  split n p = isoToEquiv (iso (pack n p) (join n p) (pack-join n p) (join-pack n p))

module Between {w₀ c₀ r₀ w₁ c₁ r₁} (S : RP.Signature w₀ c₀ r₀) (T : RP.Signature w₁ c₁ r₁) where
  module Base = RelationalPlay.Between S T
  module LC = HandlerFrontier.Checkpoints S
  module RC = HandlerFrontier.Checkpoints T
  module L = RP.Protocol S
  module R = RP.Protocol T

  module Lifted {e a b z} (B : Base.Bridge e) {A : L.World → Type a} {D : R.World → Type b}
                (ValueR : ∀ {x y} → Base.Bridge.WorldR B x y → A x → D y → Type z) where
    open Base.Bridge B
    open Base.Lifted B ValueR
    open Prefix.Between.Lifted S T B ValueR

    module LS = Sample S
    module RS = Sample T

    -- For these *fixed plays*, comparison is exactly a prefix witness and
    -- a comparison of the two remaining plays under its chosen cut witness.
    Parts : ∀ {x y s p q} (n : ℕ) (d : ProgramR {x} {y} s p q) → L.Play p → R.Play q → Type e
    Parts {p = p} {q} n d ρ τ =
      Σ[ h ∈ PrefixR n d (LS.take n p ρ) (RS.take n q τ) ]
        PlayR (residualR n d (LS.take n p ρ) (RS.take n q τ) h) (LS.rest n p ρ) (RS.rest n q τ)

    factor : ∀ {x y s p q} (n : ℕ) (d : ProgramR {x} {y} s p q) (ρ : L.Play p) (τ : R.Play q) →
             PlayR d ρ τ ≃ Parts n d ρ τ
    factor zero d ρ τ = isoToEquiv (iso (tt* ,_) snd (λ _ → refl) (λ _ → refl))
    factor (suc n) (retR v) ρ τ = isoToEquiv (iso (tt* ,_) snd (λ _ → refl) (λ _ → refl))
    factor (suc n) (callR o k) (v , ρ) (u , τ) =
      Σ-cong-equiv-snd (λ t → factor n (k v u t) ρ τ) ∙ₑ invEquiv Σ-assoc-≃

    -- Relating two captures taken in succession uses the first prefix's
    -- actual evidence when selecting the two residuals at the second cut.
    -- The observations themselves are split by HandlerFrontier.refine.
    Chunks : ∀ {x y s p q} (n m : ℕ) (d : ProgramR {x} {y} s p q) →
             LC.Trace (n + m) p → RC.Trace (n + m) q → Type e
    Chunks {p = p} {q} n m d α β =
      let a = LC.refine n m p .fst α
          b = RC.refine n m q .fst β
      in Σ[ h ∈ PrefixR n d (fst a) (fst b) ]
           PrefixR m (residualR n d (fst a) (fst b) h) (snd a) (snd b)

    refine : ∀ {x y s p q} (n m : ℕ) (d : ProgramR {x} {y} s p q)
             (α : LC.Trace (n + m) p) (β : RC.Trace (n + m) q) →
             PrefixR (n + m) d α β ≃ Chunks n m d α β
    refine zero m d α β = isoToEquiv (iso (tt* ,_) snd (λ _ → refl) (λ _ → refl))
    refine (suc n) zero (retR v) α β = isoToEquiv (iso (tt* ,_) snd (λ _ → refl) (λ _ → refl))
    refine (suc n) (suc m) (retR v) α β = isoToEquiv (iso (tt* ,_) snd (λ _ → refl) (λ _ → refl))
    refine (suc n) zero (callR o k) (v , α) (u , β) =
      Σ-cong-equiv-snd (λ t → refine n zero (k v u t) α β) ∙ₑ invEquiv Σ-assoc-≃
    refine (suc n) (suc m) (callR o k) (v , α) (u , β) =
      Σ-cong-equiv-snd (λ t → refine n (suc m) (k v u t) α β) ∙ₑ invEquiv Σ-assoc-≃
