{-# OPTIONS --cubical --safe --guardedness #-}
module CriticalClock where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.HLevels using (isSetRetract)
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Empty.Base using (⊥)
import PresentedImage
import TwoPort as Port

module At {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  module P = PresentedImage.At X F gate
  open P.M
  module AtLeaf {G : Type ℓ} (Γ : Con G) (x : G → X) (A : X → Type ℓ)
                (leaf : Body Γ x A) where
    open P.Scope Γ x A

    -- This critical overlap is nested: one redex erases the other.
    -- None of the independent squares in the presentation assert its filler.
    dead = branch falseT leaf leaf
    start = branch trueT leaf dead
    mid = branch trueT leaf leaf

    direct : node start ≡ node leaf
    direct = edge (β-true leaf dead)

    under-dead-arm : node start ≡ node mid
    under-dead-arm = edge (right trueT leaf (β-false leaf leaf))

    finish-outer : node mid ≡ node leaf
    finish-outer = edge (β-true leaf leaf)

    detour : node start ≡ node leaf
    detour = under-dead-arm ∙ finish-outer

    Clock : Form → Type₀
    Clock z = Port.Address (snd (clocks z))

    direct-bit : subst Clock direct false ≡ false
    direct-bit = refl

    detour-bit : subst Clock detour false ≡ true
    detour-bit = substComposite Clock under-dead-arm finish-outer false ∙
      cong (subst Clock finish-outer) (second-port-β {a = leaf} trueT (β-false leaf leaf))

    distinct : direct ≡ detour → ⊥
    distinct eqRoutes = false≢true (sym direct-bit ∙ cong (λ p → subst Clock p false) eqRoutes ∙ detour-bit)

    -- Even at the already returned body there is an observable loop.
    returning-loop : node leaf ≡ node leaf
    returning-loop = sym direct ∙ detour

    returning-bit : subst Clock returning-loop false ≡ true
    returning-bit = substComposite Clock (sym direct) detour false ∙ detour-bit

    no-set-reflection : ∀ {u} {N : Type u} (isSetN : isSet N) (normalize : Form → N)
      → (cong normalize direct ≡ cong normalize detour → direct ≡ detour) → ⊥
    no-set-reflection isSetN normalize reflect =
      distinct (reflect (isSetN _ _ (cong normalize direct) (cong normalize detour)))

    not-a-set : isSet Form → ⊥
    not-a-set set = distinct (set _ _ direct detour)

    -- Any presentation by a set with a section and a homotopy back to
    -- each source form would make this observable loop collapse.
    no-discrete-roundtrip : ∀ {u} {N : Type u} (normalize : Form → N) (readback : N → Form)
      → isSet N → ((z : Form) → readback (normalize z) ≡ z) → ⊥
    no-discrete-roundtrip normalize readback discrete roundtrip =
      not-a-set (isSetRetract normalize readback roundtrip discrete)

    no-global-contraction : ((z : Form) → node leaf ≡ z) → ⊥
    no-global-contraction paths = not-a-set (isProp→isSet (isContr→isProp (node leaf , paths)))
