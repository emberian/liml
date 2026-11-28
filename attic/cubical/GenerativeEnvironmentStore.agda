{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeEnvironmentStore where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; fiber)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (ua; ua→)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-snd)
import PureLambdaSyntax as L
import GenerativeTelescope as S
import GenerativeCutRealization

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module C = GenerativeCutRealization.Model K T Answers
  module B = C.B
  module D = B.D
  module I = B.I

  -- An environment store exposes each slot by its written de Bruijn
  -- position while retaining its dependent warrant and the entire raw cut.
  store : ∀ {Γ} → S.Tel Γ → I.Context Γ
  store {Γ} s = I.context (Σ (D.Env Γ) (C.ByVariable s)) fst

  present : ∀ {Γ} (s : S.Tel Γ) → I.World (B.worlds s) ≃ I.World (store s)
  present {Γ} s = isoToEquiv (iso split (λ z → fst (snd z))
      (λ { (δ , ω , p) i → p i , ω , λ j → p (i ∧ j) }) (λ _ → refl))
    ∙ₑ Σ-cong-equiv-snd (λ (δ : D.Env Γ) → C.pay s δ ∙ₑ invEquiv (C.dictionary s δ))
    where
    Ω = B.worlds s
    split : I.World Ω → Σ[ δ ∈ D.Env Γ ] fiber {B = D.Env Γ} (I.env Ω) δ
    split ω = I.env Ω ω , ω , refl

  -- Equality here is semantic. Source typing still requires its own
  -- generated telescope and an explicit typed substitution at every cut.
  presentation : ∀ {Γ} (s : S.Tel Γ) → B.worlds s ≡ store s
  presentation s i .I.World = ua (present s) i
  presentation {Γ} s i .I.env = ua→ {e = present s} {B = λ _ → D.Env Γ}
    {f₀ = I.env (B.worlds s)} {f₁ = I.env (store s)} (λ _ → refl) i
