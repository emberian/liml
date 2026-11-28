{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedTermTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (subst⁻Subst)
import ReflectedCalculus

module Language {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  private module L = ReflectedCalculus.Syntax Atom Edge

  -- Consumers of a type conversion need its dependent path and its
  -- cancellation law. Keeping the transport opaque avoids unfolding the
  -- entire mutual QIIT's Kan operations during boundary comparison.
  abstract
    cast : ∀ {Γ} {a b : L.Ty Γ} → a ≡ b → L.Tm Γ a → L.Tm Γ b
    cast {Γ} p t = subst (L.Tm Γ) p t

    cast-filler : ∀ {Γ} {a b : L.Ty Γ} (p : a ≡ b) (t : L.Tm Γ a) →
      PathP (λ i → L.Tm Γ (p i)) t (cast p t)
    cast-filler {Γ} p t = subst-filler (L.Tm Γ) p t

    cast-path : ∀ {Γ} {a b : L.Ty Γ} (p : a ≡ b) {u : L.Tm Γ a} {v : L.Tm Γ b} →
      PathP (λ i → L.Tm Γ (p i)) u v → cast p u ≡ v
    cast-path p h = fromPathP h

    uncast : ∀ {Γ} {a b : L.Ty Γ} (p : a ≡ b) (u : L.Tm Γ a) → cast (sym p) (cast p u) ≡ u
    uncast {Γ} p u = subst⁻Subst (L.Tm Γ) p u
