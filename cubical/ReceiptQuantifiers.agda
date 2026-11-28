{-# OPTIONS --cubical --safe --guardedness #-}
module ReceiptQuantifiers where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEquiv; _∙ₑ_; equivΠCod)
open import Cubical.Foundations.HLevels using (Π-contractDom)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Empty as Empty using (⊥)
import ResidentProtocol as RP
import RelationalPlay

-- Each old receipt determines a replay. Several old receipts may replay
-- into the same cut, and a new cut may have no old receipts at all.
module Between {w₀ c₀ r₀ w₁ c₁ r₁}
               (S : RP.Signature w₀ c₀ r₀) (T : RP.Signature w₁ c₁ r₁) where
  module P = RelationalPlay.Between S T
  module L = P.L
  module R = P.R

  module Along {e a b z} (B : P.Bridge e) {A : L.World → Type a} {D : R.World → Type b}
               (ValueR : ∀ {x y} → P.Bridge.WorldR B x y → A x → D y → Type z)
               {x y s p q} (d : P.Lifted.ProgramR B ValueR {x} {y} s p q)
               (carry : (ρ : L.Play p) → isContr (P.Lifted.RightLifts B ValueR d ρ)) where
    open P.Lifted B ValueR

    replay : L.Play p → R.Play q
    replay ρ = carry ρ .fst .fst

    -- These are dependent sums and products of evidence. In particular,
    -- two possible origins of a merged run are separately available.
    Some : ∀ {f} → (L.Play p → Type f) → R.Play q → Type (ℓ-max r₀ (ℓ-max e f))
    Some F τ = Σ[ ρ ∈ L.Play p ] Σ[ h ∈ PlayR d ρ τ ] F ρ

    Every : ∀ {f} → (L.Play p → Type f) → R.Play q → Type (ℓ-max r₀ (ℓ-max e f))
    Every F τ = (ρ : L.Play p) → PlayR d ρ τ → F ρ

    Pull : ∀ {g} → (R.Play q → Type g) → L.Play p → Type g
    Pull G ρ = G (replay ρ)

    Hom : ∀ {i f g} {I : Type i} → (I → Type f) → (I → Type g) → Type (ℓ-max i (ℓ-max f g))
    Hom {I = I} F G = (j : I) → F j → G j

    some-map : ∀ {f f'} {F : L.Play p → Type f} {F' : L.Play p → Type f'} →
               Hom F F' → Hom (Some F) (Some F')
    some-map act τ (ρ , h , v) = ρ , h , act ρ v

    every-map : ∀ {f f'} {F : L.Play p → Type f} {F' : L.Play p → Type f'} →
                Hom F F' → Hom (Every F) (Every F')
    every-map act τ all ρ h = act ρ (all ρ h)

    module _ {f g} (F : L.Play p → Type f) (G : R.Play q → Type g) where
      private
        unpack-left : Hom (Some F) G ≃
                      ((ρ : L.Play p) (target : RightLifts d ρ) → F ρ → G (target .fst))
        unpack-left = isoToEquiv (iso
          (λ t ρ target v → t (target .fst) (ρ , target .snd , v))
          (λ t τ args → t (args .fst) (τ , args .snd .fst) (args .snd .snd))
          (λ _ → refl) (λ _ → refl))

        unpack-right : Hom G (Every F) ≃
                       ((ρ : L.Play p) (target : RightLifts d ρ) → G (target .fst) → F ρ)
        unpack-right = isoToEquiv (iso
          (λ t ρ target v → t (target .fst) v ρ (target .snd))
          (λ t τ v ρ h → t ρ (τ , h) v)
          (λ _ → refl) (λ _ → refl))

      left-adjunction : Hom (Some F) G ≃ Hom F (Pull G)
      left-adjunction = unpack-left ∙ₑ equivΠCod (λ ρ →
        Π-contractDom {B = λ target → F ρ → G (target .fst)} (carry ρ))

      countranspose : Hom G (Every F) ≃ Hom (Pull G) F
      countranspose = unpack-right ∙ₑ equivΠCod (λ ρ →
        Π-contractDom {B = λ target → G (target .fst) → F ρ} (carry ρ))

      right-adjunction : Hom (Pull G) F ≃ Hom G (Every F)
      right-adjunction = invEquiv countranspose

    -- Naturality in both predicates computes at the particular replay
    -- and the relational receipt stored there.
    left-natural : ∀ {f f' g g'} {F : L.Play p → Type f} {F' : L.Play p → Type f'}
                   {G : R.Play q → Type g} {G' : R.Play q → Type g'}
                   (u : Hom F' F) (v : Hom G G') (t : Hom (Some F) G) →
      left-adjunction F' G' .fst (λ τ h → v τ (t τ (some-map u τ h))) ≡
      (λ ρ a → v (replay ρ) (left-adjunction F G .fst t ρ (u ρ a)))
    left-natural u v t = refl

    right-natural : ∀ {f f' g g'} {F : L.Play p → Type f} {F' : L.Play p → Type f'}
                    {G : R.Play q → Type g} {G' : R.Play q → Type g'}
                    (u : Hom G' G) (v : Hom F F') (t : Hom G (Every F)) →
      countranspose F' G' .fst (λ τ a → every-map v τ (t τ (u τ a))) ≡
      (λ ρ a → v ρ (countranspose F G .fst t ρ (u (replay ρ) a)))
    right-natural u v t = refl

    module EmptyFiber {f} (F : L.Play p → Type f) (τ : R.Play q)
                      (absent : (ρ : L.Play p) → PlayR d ρ τ → ⊥) where
      no-existential : Some F τ → ⊥
      no-existential (ρ , h , _) = absent ρ h

      unique-universal : isContr (Every F τ)
      unique-universal .fst ρ h = Empty.rec (absent ρ h)
      unique-universal .snd v = funExt λ ρ → funExt λ h → Empty.rec (absent ρ h)
