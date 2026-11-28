{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedRequestReadback where

open import Cubical.Foundations.Prelude hiding (Sub; comp; empty)
open import Cubical.Data.Bool.Base using (Bool; true; false)
import ReflectedRequestSubstitution

module For {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module N = ReflectedRequestSubstitution.For Atom Edge
  open N.S

  -- Explicit substitution and rekeying may occur inside any reply scope.
  -- A local test supplies a source conversion to its Boolean constructor.
  data Expr : (Γ : Con) → Key Γ → Type ℓ where
    finish : ∀ {Γ x} → Tm Γ (reply x) → Expr Γ x
    await : ∀ {Γ x} (q : Key Γ) → Tm Γ (reply (gate x q)) →
      (r : Key (Γ ▻ reply q)) → Expr (Γ ▻ reply q) r → Expr Γ x
    change : ∀ {Γ x} (q t : Key Γ) → q ≡ t → Tm Γ (reply (gate x q)) →
      (r : Key (Γ ▻ reply q)) → Expr (Γ ▻ reply q) r → Expr Γ x
    close : ∀ {Γ Δ x} → Expr Γ x → (σ : Sub Δ Γ) → Expr Δ (at x σ)
    decide : ∀ {Γ x} (flag : Tm Γ (bool Γ)) (b : Bool) → flag ≡ bit b →
      Expr Γ x → Expr Γ x → Expr Γ x

  pick : ∀ {k} {A : Type k} → Bool → A → A → A
  pick true l r = l
  pick false l r = r

  readback : ∀ {Γ x} → Expr Γ x → N.Normal Γ x
  readback (finish v) = N.give v
  readback (await q w r k) = N.ask q w r (readback k)
  readback {x = x} (change q t p w r k) =
    N.issue (subst (N.Frame x) p (w , r , readback k))
  readback (close c σ) = N.reindex (readback c) σ
  readback (decide flag b check l r) = pick b (readback l) (readback r)

  quoteNF : ∀ {Γ x} → N.Normal Γ x → Expr Γ x
  quoteNF (N.give v) = finish v
  quoteNF (N.ask q w r k) = await q w r (quoteNF k)

  stable : ∀ {Γ x} (n : N.Normal Γ x) → readback (quoteNF n) ≡ n
  stable (N.give v) = refl
  stable (N.ask q w r k) i = N.ask q w r (stable k i)

  normalize : ∀ {Γ x} → Expr Γ x → Expr Γ x
  normalize c = quoteNF (readback c)

  idempotent : ∀ {Γ x} (c : Expr Γ x) → normalize (normalize c) ≡ normalize c
  idempotent c = cong quoteNF (stable (readback c))
