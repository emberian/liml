{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedIdentity where

open import Cubical.Foundations.Prelude
import ReflectedJudgments
import ReflectedTermIdentity

module Reflection {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module R = ReflectedJudgments.Tower Atom Edge
  module L = R.L

  module Id = ReflectedTermIdentity.Identity Atom Edge
  open Id public using (internal; internal-refl; internal-square)

  abstract
    -- Build actual lower proof code from the particular upper program's
    -- result. Varying the returned derivation varies this lower term.
    consume : ∀ {Γ a} {s t : L.Tm Γ a} (p : s ≡ t) →
              L.Tm Γ (L.idT a s t)
    consume {Γ} {a} {s} {t} p = internal
      (R.M.result (R.program 3) (R.install R.compare-terms) (Γ , a , (s , t) , p , tt*))
      where open import Cubical.Data.Unit.Base using (tt*)

    consume-is-internal : ∀ {Γ a} {s t : L.Tm Γ a} (p : s ≡ t) → consume p ≡ internal p
    consume-is-internal p = refl

  module Read {m} (X : Type m) (F : X → Type m) (policy : X → X → X)
              (point : Atom → X) (path : (a b : Atom) → Edge a b → point a ≡ point b) where
    module M = L.Model X F policy point path

    open Id.Read X F policy point path public using (exact)

    use-witness : ∀ {Γ a} {s t : L.Tm Γ a} (p : s ≡ t) (b : L.Ty (Γ L.▻ a))
                  (u : L.Tm Γ (L.pull b (L.single s))) (γ : M.Env Γ) →
          M.val (L.move b (internal p) u) γ ≡
          subst (λ v → M.El b (γ , v)) (cong (λ z → M.val z γ) p) (M.val u γ)
    use-witness p b u γ = cong (λ e → subst (λ v → M.El b (γ , v)) e (M.val u γ)) (exact p γ)

    received-exact : ∀ {Γ a} {s t : L.Tm Γ a} (p : s ≡ t) (γ : M.Env Γ) →
                     M.val (consume p) γ ≡ cong (λ z → M.val z γ) p
    received-exact p γ = cong (λ z → M.val z γ) (consume-is-internal p) ∙ exact p γ
