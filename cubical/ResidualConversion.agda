{-# OPTIONS --cubical --safe --guardedness #-}
module ResidualConversion where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Foundations.Univalence using (pathToEquiv)
import PresentedImage
import TwoPort

-- Change representatives at BOTH ends of a derivation. The interior is
-- transported as a path; it can carry an observable clock loop.
module Routes {ℓ : Level} {Z : Type ℓ} where
  residual-equiv : ∀ {a a′ b b′ : Z} (l : a ≡ a′) (r : b ≡ b′)
                 → (a ≡ b) ≃ (a′ ≡ b′)
  residual-equiv l r = pathToEquiv (λ i → l i ≡ r i)

  residual : ∀ {a a′ b b′ : Z} (l : a ≡ a′) (r : b ≡ b′)
           → a ≡ b → a′ ≡ b′
  residual l r = fst (residual-equiv l r)

  slide : ∀ {a a′ b b′ : Z} (l : a ≡ a′) (r : b ≡ b′) (p : a ≡ b)
        → PathP (λ i → l i ≡ r i) p (residual l r p)
  slide l r = transport-filler (λ i → l i ≡ r i)

  residual-unit : ∀ {a a′ : Z} (l : a ≡ a′) → residual l l refl ≡ refl
  residual-unit l = fromPathP (λ i → refl {x = l i})

  residual-sequence : ∀ {a a′ b b′ c c′ : Z}
    (l : a ≡ a′) (m : b ≡ b′) (r : c ≡ c′) (p : a ≡ b) (q : b ≡ c)
    → residual l r (p ∙ q) ≡ residual l m p ∙ residual m r q
  residual-sequence l m r p q =
    fromPathP {A = λ i → l i ≡ r i} (λ i → slide l m p i ∙ slide m r q i)

  residual-inverse : ∀ {a a′ b b′ : Z} (l : a ≡ a′) (r : b ≡ b′) (p : a ≡ b)
    → residual r l (sym p) ≡ sym (residual l r p)
  residual-inverse l r p =
    fromPathP {A = λ i → r i ≡ l i} (λ i → sym (slide l r p i))

  -- Reindex a *whole dependent derivation*, with the supplied evidence
  -- at each end. This is invertible even when its proof fibers have loops.
  evidence-equiv : ∀ {u} (E : Z → Type u) {a a′ b b′}
    (l : a ≡ a′) (r : b ≡ b′) (p : a ≡ b) (v : E a) (w : E b)
    → PathP (λ j → E (p j)) v w ≃
      PathP (λ j → E (residual l r p j)) (subst E l v) (subst E r w)
  evidence-equiv E l r p v w = pathToEquiv (λ i →
    PathP (λ j → E (slide l r p i j))
      (transport-filler (cong E l) v i) (transport-filler (cong E r) w i))

  observe : ∀ {u} (E : Z → Type u) {a a′ b b′}
    (l : a ≡ a′) (r : b ≡ b′) (p : a ≡ b) (v : E a)
    → subst E (residual l r p) (subst E l v) ≡ subst E r (subst E p v)
  observe E l r p v = fromPathP (fst (evidence-equiv E l r p v (subst E p v))
                                     (transport-filler (cong E p) v))

-- Plug the existing source presentation, its dependent execution receipts,
-- and its independent port clock into the SAME representative change.
module Images {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  module T = PresentedImage.At X F gate
  module M = T.M
  module Scope {G : Type ℓ} (Γ : M.Con G) (x : G → X) (A : X → Type ℓ) where
    open T.Scope Γ x A
    module R = Routes {Z = Form}
    Receipt : G → Form → Type ℓ
    Receipt g z = M.P.Play (execute z g)

    readback : (g : G) (z : Form) → Receipt g z → Σ X A
    readback g z v = M.P.end (execute z g) v , M.P.value (execute z g) v

    sound-readback : (g : G) {a a′ b b′ : Form}
      (l : a ≡ a′) (r : b ≡ b′) (p : a ≡ b) (v : Receipt g a) →
      readback g b′ (subst (Receipt g) (R.residual l r p) (subst (Receipt g) l v)) ≡
      readback g b′ (subst (Receipt g) r (subst (Receipt g) p v))
    sound-readback g {b′ = b′} l r p v = cong (readback g b′) (R.observe (Receipt g) l r p v)

    Clock : Form → Type₀
    Clock z = TwoPort.Address (snd (clocks z))

    sound-clock : ∀ {a a′ b b′ : Form}
      (l : a ≡ a′) (r : b ≡ b′) (p : a ≡ b) (v : Clock a) →
      subst Clock (R.residual l r p) (subst Clock l v) ≡ subst Clock r (subst Clock p v)
    sound-clock = R.observe Clock
