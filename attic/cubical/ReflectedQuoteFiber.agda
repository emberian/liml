{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedQuoteFiber where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; equiv-proof; invEquiv; _∙ₑ_)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.HLevels using (isProp→isContrPath)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Path using (compPathlEquiv; compPathl-isEquiv)
open import Cubical.Data.Sigma using (Σ-contractFst; Σ-contractSnd; Σ-cong-equiv-snd)
import ReflectedContextualQuote

module Split {a c} {A : Type a} {C : Type c}
  (s : A → C) (r : C → A) (β : (x : A) → r (s x) ≡ x) (z : C) where

  Coherent = Σ[ p ∈ s (r z) ≡ z ] cong r p ≡ β (r z)

  private
    -- If q presents z by s x, the comparison t from r z to x is forced
    -- up to all higher paths by cong r q ∙ t ≡ β x.
    Triangle : fiber s z → Type a
    Triangle (x , q) = Σ[ t ∈ r z ≡ x ] cong r q ∙ t ≡ β x

    unique-triangle : (v : fiber s z) → isContr (Triangle v)
    unique-triangle (x , q) = compPathl-isEquiv (cong r q) .equiv-proof (β x)

    Over : singl (r z) → Type (ℓ-max a c)
    Over (x , t) = Σ[ q ∈ s x ≡ z ] cong r q ∙ t ≡ β x

    exchange : Σ (singl (r z)) Over ≃ Σ (fiber s z) Triangle
    exchange = isoToEquiv (iso
      (λ { ((x , t) , q , h) → (x , q) , t , h })
      (λ { ((x , q) , t , h) → (x , t) , q , h })
      (λ _ → refl) (λ _ → refl))

  realize : Coherent ≃ fiber s z
  realize = Σ-cong-equiv-snd (λ p → invEquiv (compPathlEquiv (rUnit (cong r p))))
    ∙ₑ invEquiv (Σ-contractFst {B = Over} (isContrSingl (r z)))
    ∙ₑ exchange ∙ₑ Σ-contractSnd unique-triangle

  classify : fiber s z ≃ Coherent
  classify = invEquiv realize

  recover : (v : Coherent) → realize .fst v ≡ (r z , v .fst)
  recover _ = refl

  set-body-fiber : isSet A → fiber s z ≃ (s (r z) ≡ z)
  set-body-fiber set = classify ∙ₑ
    Σ-contractSnd (λ p → isProp→isContrPath (set _ _) (cong r p) (β (r z)))

module For {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  private module Q = ReflectedContextualQuote.For Atom Edge

  quotation-fiber : ∀ {Γ a} (z : Q.Code {Γ} a) →
    fiber (Q.emit {Γ} {a}) z ≃
    (Σ[ p ∈ Q.requote z ≡ z ] cong Q.reopen p ≡ Q.reopen-emit (Q.reopen z))
  quotation-fiber {Γ} {a} = Split.classify (Q.emit {Γ} {a}) Q.reopen Q.reopen-emit

  module Splices {Γ : Q.S.Con} (a : Q.S.Ty Γ) where
    private module S = Q.S

    Probe : Type ℓ
    Probe = (Δ : S.Con) (σ : S.Sub Δ Γ) → S.Tm Δ (S.pull a σ)

    quote-all : S.Tm Γ a → Probe
    quote-all t Δ σ = S.splice (S.box Γ t) σ

    read : Probe → S.Tm Γ a
    read F = subst (S.Tm Γ) (S.ty-id a) (F Γ S.ident)

    Agreement : Probe → Type ℓ
    Agreement F = (Δ : S.Con) (σ : S.Sub Δ Γ) → quote-all (read F) Δ σ ≡ F Δ σ

    -- All substitutions test the proposed family. Only the identity
    -- experiment enters the higher equation, after correcting its type.
    Normalized : (F : Probe) → Agreement F → Type ℓ
    Normalized F p = cong (subst (S.Tm Γ) (S.ty-id a)) (p Γ S.ident)
                   ≡ Q.reopen-emit (read F)

    all-context-splice-fiber : (F : Probe) →
      fiber quote-all F ≃ Σ (Agreement F) (Normalized F)
    all-context-splice-fiber F = Split.classify quote-all read Q.reopen-emit F ∙ₑ
      isoToEquiv (iso
        (λ v → (λ Δ σ i → v .fst i Δ σ) , v .snd)
        (λ v → (λ i Δ σ → v .fst Δ σ i) , v .snd)
        (λ _ → refl) (λ _ → refl))

-- For the identity retraction of the circle the loop is a candidate path.
-- Its winding prevents it from having the coherence required of a presentation.
module CircleExample where
  import Cubical.HITs.S1.Base as Circle
  open import Cubical.Data.Int using (0≢1-ℤ)
  open import Cubical.Data.Empty.Base using (⊥)

  loop-has-no-coherence : cong (λ (x : Circle.S¹) → x) Circle.loop ≡ refl → ⊥
  loop-has-no-coherence θ = 0≢1-ℤ (cong Circle.winding (sym θ))

  private module Id = Split (λ (x : Circle.S¹) → x) (λ x → x) (λ _ → refl) Circle.base

  loop-not-in-image : (v : Id.Coherent) → v .fst ≡ Circle.loop → ⊥
  loop-not-in-image (p , θ) at-loop = loop-has-no-coherence (sym at-loop ∙ θ)
