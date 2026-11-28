{-# OPTIONS --cubical --safe --guardedness #-}
module RelationalPlay where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isContrRetract; isContrΣ)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import ResidentProtocol as RP

-- Each related reply chooses both successor worlds and their particular
-- relation witness. The witness may affect the rest of the computation.
module Between {w₀ c₀ r₀ w₁ c₁ r₁}
               (S : RP.Signature w₀ c₀ r₀) (T : RP.Signature w₁ c₁ r₁) where
  module L = RP.Protocol S
  module R = RP.Protocol T

  signature-level = ℓ-max (ℓ-max w₀ (ℓ-max c₀ r₀)) (ℓ-max w₁ (ℓ-max c₁ r₁))

  record Bridge (e : Level) : Type (ℓ-max signature-level (ℓ-suc e)) where
    field
      WorldR : L.World → R.World → Type e
      CommandR : ∀ {x y} → WorldR x y → L.Command x → R.Command y → Type e
      AnswerR : ∀ {x y s c d} → CommandR {x} {y} s c d → L.Answer x c → R.Answer y d → Type e
      nextR : ∀ {x y s c d} {o : CommandR {x} {y} s c d} {v u} →
              AnswerR o v u → WorldR (L.next x c v) (R.next y d u)

  module Lifted {e a b z} (B : Bridge e) {A : L.World → Type a} {D : R.World → Type b}
                (ValueR : ∀ {x y} → Bridge.WorldR B x y → A x → D y → Type z) where
    open Bridge B
    program-level = ℓ-max signature-level (ℓ-max e (ℓ-max a (ℓ-max b z)))

    data ProgramR : ∀ {x y} → WorldR x y → L.Program A x → R.Program D y → Type program-level where
      retR : ∀ {x y s v u} → ValueR {x} {y} s v u → ProgramR s (L.ret v) (R.ret u)
      callR : ∀ {x y s c d k h} (o : CommandR {x} {y} s c d) →
              ((v : L.Answer x c) (u : R.Answer y d) (t : AnswerR o v u) →
                 ProgramR (nextR t) (k v) (h u)) →
              ProgramR s (L.call c k) (R.call d h)

    -- A program relation consumes *all* related replies. The two actual
    -- receipts exhibit which of those comparisons was used at each call.
    PlayR : ∀ {x y s p q} → ProgramR {x} {y} s p q → L.Play p → R.Play q → Type e
    PlayR (retR _) ρ τ = Unit*
    PlayR (callR o tails) (v , ρ) (u , τ) =
      Σ[ t ∈ AnswerR o v u ] PlayR (tails v u t) ρ τ

    endR : ∀ {x y s p q} {d : ProgramR {x} {y} s p q} {ρ τ} →
           PlayR d ρ τ → WorldR (L.end p ρ) (R.end q τ)
    endR {s = s} {d = retR _} h = s
    endR {d = callR o k} {ρ = v , ρ} {τ = u , τ} (t , h) =
      endR {d = k v u t} {ρ = ρ} {τ = τ} h

    valueR : ∀ {x y s p q} {d : ProgramR {x} {y} s p q} {ρ τ} →
             (h : PlayR d ρ τ) → ValueR (endR {d = d} {ρ = ρ} {τ = τ} h) (L.value p ρ) (R.value q τ)
    valueR {d = retR v} h = v
    valueR {d = callR o k} {ρ = v , ρ} {τ = u , τ} (t , h) =
      valueR {d = k v u t} {ρ = ρ} {τ = τ} h

    RightLifts : ∀ {x y s p q} (d : ProgramR {x} {y} s p q) → L.Play p → Type (ℓ-max r₁ e)
    RightLifts {q = q} d ρ = Σ (R.Play q) (PlayR d ρ)

    AnswerLifts : ∀ {x y s c d} (o : CommandR {x} {y} s c d) → L.Answer x c → Type (ℓ-max r₁ e)
    AnswerLifts {y = y} {d = d} o v = Σ (R.Answer y d) (AnswerR o v)

    lift-right : (offer : ∀ {x y s c d} (o : CommandR {x} {y} s c d) (v : L.Answer x c) → AnswerLifts o v) →
                 ∀ {x y s p q} (d : ProgramR {x} {y} s p q) (ρ : L.Play p) → RightLifts d ρ
    lift-right offer (retR _) _ = tt* , tt*
    lift-right offer (callR o k) (v , ρ) with offer o v
    ... | u , t with lift-right offer (k v u t) ρ
    ... | τ , h = (u , τ) , t , h

    -- The residual choices split over the exact first reply and its
    -- evidence. Uniqueness includes equality of the entire supplied evidence.
    unique-right : (offer : ∀ {x y s c d} (o : CommandR {x} {y} s c d) (v : L.Answer x c) →
                              isContr (AnswerLifts o v)) →
                   ∀ {x y s p q} (d : ProgramR {x} {y} s p q) (ρ : L.Play p) → isContr (RightLifts d ρ)
    unique-right offer (retR _) _ = (tt* , tt*) , λ { (tt* , tt*) → refl }
    unique-right offer (callR o k) (v , ρ) =
      isContrRetract (λ { ((u , τ) , t , h) → (u , t) , τ , h })
                     (λ { ((u , t) , τ , h) → (u , τ) , t , h })
                     (λ _ → refl)
                     (isContrΣ (offer o v) λ { (u , t) → unique-right offer (k v u t) ρ })
