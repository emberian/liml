{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxCompositePrefixAssocFlat where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-snd; ≃-×)
open import Cubical.Foundations.Equiv.Base using (idEquiv)

-- B and C are the two intermediate captures.  Each proof is indexed by
-- every capture on which it depends; none of the three proofs is truncated.
module History {b c p q r} (B : Type b) (C : Type c)
  (P : B → Type p) (Q : B → C → Type q) (R : C → Type r) where

  Flat = Σ[ β ∈ B ] Σ[ γ ∈ C ] (P β × Q β γ × R γ)
  ThroughB : C → Type (ℓ-max b (ℓ-max p q))
  ThroughB γ = Σ[ β ∈ B ] (P β × Q β γ)
  ThroughC : B → Type (ℓ-max c (ℓ-max q r))
  ThroughC β = Σ[ γ ∈ C ] (Q β γ × R γ)

  private
    flatten₁ : (Σ[ γ ∈ C ] (ThroughB γ × R γ)) ≃ Flat
    flatten₁ = isoToEquiv (iso
      (λ { (γ , (β , h , k) , l) → β , γ , h , k , l })
      (λ { (β , γ , h , k , l) → γ , (β , h , k) , l })
      (λ _ → refl) (λ _ → refl))

    flatten₂ : (Σ[ β ∈ B ] (P β × ThroughC β)) ≃ Flat
    flatten₂ = isoToEquiv (iso
      (λ { (β , h , γ , k , l) → β , γ , h , k , l })
      (λ { (β , γ , h , k , l) → β , h , γ , k , l })
      (λ _ → refl) (λ _ → refl))

  from-left : ∀ {u v} {L : Type u} {X : C → Type v}
    → L ≃ (Σ[ γ ∈ C ] (X γ × R γ)) → ((γ : C) → X γ ≃ ThroughB γ) → L ≃ Flat
  from-left outer inner =
    outer ∙ₑ Σ-cong-equiv-snd (λ γ → ≃-× (inner γ) (idEquiv (R γ))) ∙ₑ flatten₁

  from-right : ∀ {u v} {A : Type u} {Y : B → Type v}
    → A ≃ (Σ[ β ∈ B ] (P β × Y β)) → ((β : B) → Y β ≃ ThroughC β) → A ≃ Flat
  from-right outer inner =
    outer ∙ₑ Σ-cong-equiv-snd (λ β → ≃-× (idEquiv (P β)) (inner β)) ∙ₑ flatten₂
