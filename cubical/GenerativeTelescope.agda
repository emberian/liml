{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeTelescope where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaSyntax as L

-- A binder records the code of its family in its particular syntactic
-- prefix. Evaluation at host worlds is a separate operation.
data Ty (Γ : L.Ctx) : L.Ty → Type where
  name : Ty Γ L.key
  reply : L.Term Γ L.key → Ty Γ L.ticket
  pi : ∀ {a b} → Ty Γ a → Ty (Γ L.▻ a) b → Ty Γ (a L.⇒ b)
  sigma : ∀ {a b} → Ty Γ a → Ty (Γ L.▻ a) b → Ty Γ (a L.⊗ b)

renTy : ∀ {Γ Δ a} → L.Ren Γ Δ → Ty Γ a → Ty Δ a
renTy r name = name
renTy r (reply k) = reply (L.rename r k)
renTy r (pi A B) = pi (renTy r A) (renTy (L.liftR r) B)
renTy r (sigma A B) = sigma (renTy r A) (renTy (L.liftR r) B)

subTy : ∀ {Γ Δ a} → L.Sub Γ Δ → Ty Γ a → Ty Δ a
subTy σ name = name
subTy σ (reply k) = reply (L.substT σ k)
subTy σ (pi A B) = pi (subTy σ A) (subTy (L.liftS σ) B)
subTy σ (sigma A B) = sigma (subTy σ A) (subTy (L.liftS σ) B)

wkTy : ∀ {Γ a b} → Ty Γ a → Ty (Γ L.▻ b) a
wkTy = renTy L.wk

atTy : ∀ {Γ a b} → Ty (Γ L.▻ a) b → L.Term Γ a → Ty Γ b
atTy B x = subTy (L.single x) B

data Tel : L.Ctx → Type where
  root : Tel L.∅
  snoc : ∀ {Γ a} → Tel Γ → Ty Γ a → Tel (Γ L.▻ a)

lookup : ∀ {Γ a} → Tel Γ → L.Var Γ a → Ty Γ a
lookup (snoc T A) L.vz = wkTy A
lookup (snoc T A) (L.vs v) = wkTy (lookup T v)

-- Congruence of type codes uses only written conversions at reply keys.
-- Domains in pi and sigma compare in the same erased variable scope.
infix 4 _≅_
data _≅_ {Γ : L.Ctx} : ∀ {a} → Ty Γ a → Ty Γ a → Type where
  eq-name : name ≅ name
  eq-reply : ∀ {k l} → k L.≈ l → reply k ≅ reply l
  eq-pi : ∀ {a b} {A A′ : Ty Γ a} {B B′ : Ty (Γ L.▻ a) b} →
    A ≅ A′ → B ≅ B′ → pi A B ≅ pi A′ B′
  eq-sigma : ∀ {a b} {A A′ : Ty Γ a} {B B′ : Ty (Γ L.▻ a) b} →
    A ≅ A′ → B ≅ B′ → sigma A B ≅ sigma A′ B′

mutual
  data Form {Γ : L.Ctx} (T : Tel Γ) : ∀ {a} → Ty Γ a → Type where
    nameF : Form T name
    replyF : ∀ {k} → Has T name k → Form T (reply k)
    piF : ∀ {a b} {A : Ty Γ a} {B : Ty (Γ L.▻ a) b} →
      Form T A → Form (snoc T A) B → Form T (pi A B)
    sigmaF : ∀ {a b} {A : Ty Γ a} {B : Ty (Γ L.▻ a) b} →
      Form T A → Form (snoc T A) B → Form T (sigma A B)

  data Has {Γ : L.Ctx} (T : Tel Γ) : ∀ {a} → Ty Γ a → L.Term Γ a → Type where
    var : ∀ {a} (v : L.Var Γ a) → Has T (lookup T v) (L.var v)
    lam : ∀ {a b} {A : Ty Γ a} {B : Ty (Γ L.▻ a) b} {t} →
      Form T A → Has (snoc T A) B t → Has T (pi A B) (L.lam t)
    app : ∀ {a b} {A : Ty Γ a} {B : Ty (Γ L.▻ a) b} {f x} →
      Form (snoc T A) B → Has T (pi A B) f → Has T A x → Has T (atTy B x) (L.app f x)
    pair : ∀ {a b} {A : Ty Γ a} {B : Ty (Γ L.▻ a) b} {x y} →
      Form (snoc T A) B → Has T A x → Has T (atTy B x) y → Has T (sigma A B) (L.pairT x y)
    first : ∀ {a b} {A : Ty Γ a} {B : Ty (Γ L.▻ a) b} {p} →
      Form T A → Has T (sigma A B) p → Has T A (L.firstT p)
    second : ∀ {a b} {A : Ty Γ a} {B : Ty (Γ L.▻ a) b} {p} →
      Form T A → Form (snoc T A) B → Has T (sigma A B) p → Has T (atTy B (L.firstT p)) (L.secondT p)
    conv : ∀ {a} {A B : Ty Γ a} {t} → A ≅ B → Form T B → Has T A t → Has T B t

data Valid : ∀ {Γ} → Tel Γ → Type where
  rootV : Valid root
  snocV : ∀ {Γ a} {T : Tel Γ} {A : Ty Γ a} → Valid T → Form T A → Valid (snoc T A)
