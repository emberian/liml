{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionLambdaNormal where

open import Cubical.Foundations.Prelude hiding (Sub)
import ConversionLambda

module For {ℓ} (Base : Type ℓ) (Constant : ConversionLambda.Over.Sort Base → Type ℓ) where
  open ConversionLambda.Over Base public
  open Language Constant public

  -- A semantic function can be run after extending or renaming its context.
  Val : Ctx → Sort → Type ℓ
  Val Γ (ground b) = Ne Γ (ground b)
  Val Γ (A ⇒ B) = ∀ {Δ} → Ren Γ Δ → Val Δ A → Val Δ B

  renV : ∀ {Γ Δ A} → Ren Γ Δ → Val Γ A → Val Δ A
  renV {A = ground b} r = renNe r
  renV {A = A ⇒ B} r f s v = f (thenR r s) v

  mutual
    reflect : ∀ {Γ A} → Ne Γ A → Val Γ A
    reflect {A = ground b} n = n
    reflect {A = A ⇒ B} n r a = reflect {A = B} (renNe r n · quoteV {A = A} a)

    quoteV : ∀ {Γ A} → Val Γ A → Nf Γ A
    quoteV {A = ground b} = atom
    quoteV {A = A ⇒ B} f = abs (quoteV {A = B} (f wk (reflect {A = A} (head vz))))

  Env : Ctx → Ctx → Type ℓ
  Env Γ Δ = ∀ {A} → Var Γ A → Val Δ A

  fresh : ∀ {Γ} → Env Γ Γ
  fresh {A = A} x = reflect {A = A} (head x)

  extend : ∀ {Γ Δ A} → Env Γ Δ → Val Δ A → Env (Γ ▻ A) Δ
  extend {Δ = Δ} η a = splitVar (λ {C} _ → Val Δ C) a η

  weakenEnv : ∀ {Γ Δ Θ} → Ren Δ Θ → Env Γ Δ → Env Γ Θ
  weakenEnv r η {A} v = renV {A = A} r (η v)

  eval : ∀ {Γ Δ A} → Term Γ A → Env Γ Δ → Val Δ A
  eval (var v) η = η v
  eval (con k) η = reflect (ncon k)
  eval (lam b) η r a = eval b (extend (weakenEnv r η) a)
  eval (app f a) η = eval f η idR (eval a η)

  nf : ∀ {Γ A} → Term Γ A → Nf Γ A
  nf {A = A} t = quoteV {A = A} (eval t fresh)
