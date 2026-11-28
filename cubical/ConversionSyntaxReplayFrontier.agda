{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxReplayFrontier where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEquiv; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv; isPropΣ)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_; isProp≤; suc-≤-suc; pred-≤-pred; zero-≤; ¬-<-zero)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Unit.Base using (tt*)
import ConversionSyntaxReplayPrefix as PR
import FirstUnmatchedReply
import HandlerFrontier as HF
import RelationalPlay
import ResidentProtocol as RP

import ConversionSyntaxReplayFrontierCore as Core
open Core using (module Capture) public

module Between {w₀ c₀ r₀ w₁ c₁ r₁} (S : RP.Signature w₀ c₀ r₀) (T : RP.Signature w₁ c₁ r₁) where
  module P = RelationalPlay.Between S T
  module L = P.L
  module R = P.R
  module LC = HF.Checkpoints S
  module RC = HF.Checkpoints T

  module Lifted {e a b z} (B : P.Bridge e) {A : L.World → Type a} {D : R.World → Type b}
                (ValueR : ∀ {x y} → P.Bridge.WorldR B x y → A x → D y → Type z) where
    open P.Lifted B ValueR
    open Core.Between.Lifted S T B {A = A} {D = D} ValueR public using (module Sources; module Prefix; module Left; module Right; module Relation; captureR; Origins; origins-as-receipts; First; classify; no-source; first-is-prop)

    -- Offsets count consumed answers from zero; budget exhaustion and
    -- returning early never fabricate an offending event.
    offset : ∀ {x y s p q} (n : ℕ) (d : ProgramR {x} {y} s p q) (β : RC.Trace n q) → First n d β → ℕ
    offset zero d _ f = Empty.rec (lower f)
    offset (suc n) (retR _) _ f = Empty.rec (lower f)
    offset (suc n) (callR o k) (u , β) (inl _) = zero
    offset (suc n) (callR o k) (u , β) (inr (c , f)) =
      suc (offset n (k (c .fst .fst) u (c .fst .snd)) β f)

