{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedTermIdentity where

open import Cubical.Foundations.Prelude
import ReflectedCalculus

module Identity {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module L = ReflectedCalculus.Syntax Atom Edge

  -- Eliminate the GENERATED identity of two lower terms into their own
  -- object-language identity type. In particular this works for a witness
  -- obtained as the last response in a dependent resident conversation.
  abstract
    internal : ∀ {Γ a} {s t : L.Tm Γ a} → s ≡ t → L.Tm Γ (L.idT a s t)
    internal {Γ} {a} {s} = J (λ t _ → L.Tm Γ (L.idT a s t)) (L.same s)

    internal-refl : ∀ {Γ a} (s : L.Tm Γ a) → internal (refl {x = s}) ≡ L.same s
    internal-refl {Γ} {a} s = JRefl (λ t _ → L.Tm Γ (L.idT a s t)) (L.same s)

  internal-square : ∀ {Γ a} {s t : L.Tm Γ a} {p q : s ≡ t} →
                    p ≡ q → L.Tm Γ (L.idT (L.idT a s t) (internal p) (internal q))
  internal-square h = internal (cong internal h)

  module Read {m} (X : Type m) (F : X → Type m) (policy : X → X → X)
              (point : Atom → X) (path : (a b : Atom) → Edge a b → point a ≡ point b) where
    module M = L.Model X F policy point path

    exact : ∀ {Γ a} {s t : L.Tm Γ a} (p : s ≡ t) (γ : M.Env Γ) →
            M.val (internal p) γ ≡ cong (λ z → M.val z γ) p
    exact {s = s} p γ = J (λ t e → M.val (internal e) γ ≡ cong (λ z → M.val z γ) e)
                          (cong (λ z → M.val z γ) (internal-refl s)) p
