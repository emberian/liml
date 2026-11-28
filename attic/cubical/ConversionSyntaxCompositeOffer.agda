{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxCompositeOffer where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.HLevels using (isContrΣ; isOfHLevelRespectEquiv)
import ResidentProtocol as RP
import RelationalPlay
import ConversionSyntaxCompositeBridge

module _ {w c r w′ c′ r′ e} {S : RP.Signature w c r} {T : RP.Signature w′ c′ r′}
  (B : RelationalPlay.Between.Bridge S T e) where
  private
    module L = RP.Protocol S using (Answer)
    module R = RP.Protocol T using (Answer)
    module D = RelationalPlay.Between.Bridge B

  AnswerLifts : ∀ {x y s o u} → D.CommandR {x} {y} s o u → L.Answer x o → Type (ℓ-max r′ e)
  AnswerLifts {y = y} {u = u} h v = Σ (R.Answer y u) (D.AnswerR h v)

  Offer : Type (ℓ-max (RelationalPlay.Between.signature-level S T) e)
  Offer = ∀ {x y s o u} (h : D.CommandR {x} {y} s o u) (v : L.Answer x o) → AnswerLifts h v

  GoodOffer : Type (ℓ-max (RelationalPlay.Between.signature-level S T) e)
  GoodOffer = ∀ {x y s o u} (h : D.CommandR {x} {y} s o u) (v : L.Answer x o) →
    isContr (AnswerLifts h v)

module Chain {w₀ c₀ r₀ w₁ c₁ r₁ w₂ c₂ r₂ e f}
  (S : RP.Signature w₀ c₀ r₀) (T : RP.Signature w₁ c₁ r₁) (U : RP.Signature w₂ c₂ r₂)
  (B : RelationalPlay.Between.Bridge S T e) (C : RelationalPlay.Between.Bridge T U f) where
  module J = ConversionSyntaxCompositeBridge.Chain S T U B C
    using (WorldR; CommandR; module CommandR; via-answer; bridge)
  private module L = RP.Protocol S using (Answer)

  -- Factor a lifted outer reply through its chosen middle reply. Both
  -- witnesses travel with it, including any paths between such choices.
  split-answer : ∀ {x z} {s : J.WorldR x z} {o u} (h : J.CommandR s o u) (v : L.Answer x o) →
    AnswerLifts J.bridge h v ≃
      (Σ[ a ∈ AnswerLifts B (J.CommandR.first h) v ] AnswerLifts C (J.CommandR.second h) (fst a))
  split-answer h v = isoToEquiv (iso
    (λ { (w , J.via-answer m b c) → (m , b) , w , c })
    (λ { ((m , b) , w , c) → w , J.via-answer m b c })
    (λ _ → refl) (λ _ → refl))

  lift02 : Offer B → Offer C → Offer J.bridge
  lift02 first second h v with first (J.CommandR.first h) v
  ... | m , b with second (J.CommandR.second h) m
  ... | w , c = w , J.via-answer m b c

  offer02 : GoodOffer B → GoodOffer C → GoodOffer J.bridge
  offer02 first second h v = isOfHLevelRespectEquiv 0 (invEquiv (split-answer h v))
    (isContrΣ (first (J.CommandR.first h) v) λ a → second (J.CommandR.second h) (fst a))
