{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxReplayPrefix where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isContrRetract; isContrΣ)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import ResidentProtocol as RP
import RelationalPlay
import HandlerFrontier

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

    -- A prefix ends at budget exhaustion or arrival at a return. Each
    -- consumed reply records the witness needed to select the next relation.
    PrefixR : ∀ {x y s p q} (n : ℕ) (d : ProgramR {x} {y} s p q) →
      LC.Trace n p → RC.Trace n q → Type e
    PrefixR zero d _ _ = Unit*
    PrefixR (suc n) (retR _) _ _ = Unit*
    PrefixR (suc n) (callR o k) (v , α) (u , β) =
      Σ[ t ∈ AnswerR o v u ] PrefixR n (k v u t) α β

    cutR : ∀ {x y s p q} (n : ℕ) (d : ProgramR {x} {y} s p q)
      (α : LC.Trace n p) (β : RC.Trace n q) → PrefixR n d α β →
      WorldR (fst (LC.after n p α)) (fst (RC.after n q β))
    cutR {s = s} zero d _ _ _ = s
    cutR {s = s} (suc n) (retR _) _ _ _ = s
    cutR (suc n) (callR o k) (v , α) (u , β) (t , h) = cutR n (k v u t) α β h

    residualR : ∀ {x y s p q} (n : ℕ) (d : ProgramR {x} {y} s p q)
      (α : LC.Trace n p) (β : RC.Trace n q) (h : PrefixR n d α β) →
      ProgramR (cutR n d α β h) (snd (LC.after n p α)) (snd (RC.after n q β))
    residualR zero d _ _ _ = d
    residualR (suc n) (retR v) _ _ _ = retR v
    residualR (suc n) (callR o k) (v , α) (u , β) (t , h) = residualR n (k v u t) α β h

    PrefixLifts : ∀ {x y s p q} (n : ℕ) (d : ProgramR {x} {y} s p q) →
      LC.Trace n p → Type (ℓ-max r₁ e)
    PrefixLifts {q = q} n d α = Σ[ β ∈ RC.Trace n q ] PrefixR n d α β

    unique-prefix : (offer : ∀ {x y s c d} (o : CommandR {x} {y} s c d) (v : L.Answer x c) →
                              isContr (AnswerLifts o v)) →
      ∀ {x y s p q} (n : ℕ) (d : ProgramR {x} {y} s p q) (α : LC.Trace n p) →
      isContr (PrefixLifts n d α)
    unique-prefix offer zero d _ = (tt* , tt*) , λ _ → refl
    unique-prefix offer (suc n) (retR _) _ = (tt* , tt*) , λ _ → refl
    unique-prefix offer (suc n) (callR o k) (v , α) =
      isContrRetract (λ { ((u , β) , t , h) → (u , t) , β , h })
                     (λ { ((u , t) , β , h) → (u , β) , t , h })
                     (λ _ → refl)
                     (isContrΣ (offer o v) λ { (u , t) → unique-prefix offer n (k v u t) α })
