{-# OPTIONS --cubical --safe --guardedness #-}
module FaceMonodromy where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; fiber; isPropIsEquiv)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv; invIso)
open import Cubical.Foundations.Univalence using (pathToEquiv; univalenceIso)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Foundations.GroupoidLaws using (rCancel)
open import Cubical.Foundations.Transport using (transportComposite)
open import Cubical.Functions.FunExtEquiv using (funExtIso)
open import Cubical.Data.Sigma.Properties using (isEmbeddingFstΣProp)
import FaceAttachment

-- Grow an arbitrary cut by identifying one old loop with its reverse.
-- The debt for a proof-relevant old policy is a choice of involution
-- proof on its actual receipts. Different proofs may install different
-- extended policies, even when the old policy is fixed pointwise.
module At {ℓ k} {X : Type ℓ} {base : X} (loop : base ≡ base) (P : X → Type k) where
  module G = FaceAttachment.Attach loop (sym loop)
  module F = G.Policy (λ _ → Type k)

  private
    p = cong P loop
    A = P base

  carry : A → A
  carry = transport p

  all-regrafts : fiber F.restrict P ≃ ((w : A) → carry (carry w) ≡ w)
  all-regrafts = F.exact P
    ∙ₑ congEquiv {x = p} {y = sym p} (compPathlEquiv p)
    ∙ₑ pathToEquiv (λ i → p ∙ p ≡ rCancel p i)
    ∙ₑ congEquiv {x = p ∙ p} {y = refl} (isoToEquiv univalenceIso)
    ∙ₑ (cong fst , isEmbeddingFstΣProp isPropIsEquiv)
    ∙ₑ isoToEquiv (invIso funExtIso)
    ∙ₑ pathToEquiv (λ i → (w : A) → transportComposite p p w i ≡ transportRefl w i)
