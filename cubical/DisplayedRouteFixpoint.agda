{-# OPTIONS --cubical --safe --guardedness #-}
module DisplayedRouteFixpoint where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEq)
open import Cubical.Foundations.Path using (PathP≃Path; compPathlEquiv)
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.Bool.Properties using (not≢const)
open import Cubical.Data.Empty.Base using (⊥)
import TwoPort as Port

-- The observed route already carries h to k. To carry the same evidence
-- along another route, undo the observation at k and take the new route.
-- Its fixed-point paths classify all lifts, including their higher paths.
route-fixes : ∀ {ℓ m} {V : Type ℓ} (B : V → Type m) {u v : V}
  {h : B u} {k : B v} (observed canonical : u ≡ v) →
  PathP (λ i → B (observed i)) h k →
  PathP (λ i → B (canonical i)) h k ≃ (subst B (sym observed ∙ canonical) k ≡ k)
route-fixes B {h = h} {k} observed canonical carried =
  PathP≃Path (λ i → B (canonical i)) h k
  ∙ₑ compPathlEquiv (substComposite B (sym observed) canonical k
    ∙ cong (subst B canonical) (fromPathP (λ i → carried (~ i))))

-- The two families agree on their carrier at the saved port. The very
-- same route discrepancy fixes every constant bit and no address bit.
module SwappingPorts where
  loop = sym (refl {x = Port.standard}) ∙ Port.swap

  constant-fixes : (b : Bool) → subst (λ _ → Bool) loop b ≡ b
  constant-fixes b = fst (route-fixes (λ _ → Bool) {h = b} refl Port.swap refl) refl

  address-has-no-fix : (b : Bool) → (subst Port.Address loop b ≡ b) → ⊥
  address-has-no-fix b fixed = not≢const b (sym (Port.rename b) ∙ fromPathP
    (invEq (route-fixes Port.Address {h = b} refl Port.swap refl) fixed))
