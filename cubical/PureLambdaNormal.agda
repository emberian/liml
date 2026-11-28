{-# OPTIONS --cubical --safe --guardedness #-}
module PureLambdaNormal where

open import Cubical.Foundations.Prelude hiding (Sub)
open import PureLambdaSyntax public

-- A semantic function can be run after extending or renaming its context.
Val : Ctx → Ty → Type
Val Γ key = Ne Γ key
Val Γ ticket = Ne Γ ticket
Val Γ (A ⇒ B) = ∀ {Δ} → Ren Γ Δ → Val Δ A → Val Δ B

renV : ∀ {Γ Δ A} → Ren Γ Δ → Val Γ A → Val Δ A
renV {A = key} r = renNe r
renV {A = ticket} r = renNe r
renV {A = A ⇒ B} r f s v = f (thenR r s) v

mutual
  reflect : ∀ {Γ A} → Ne Γ A → Val Γ A
  reflect {A = key} n = n
  reflect {A = ticket} n = n
  reflect {A = A ⇒ B} n r a = reflect {A = B} (renNe r n · quoteV {A = A} a)

  quoteV : ∀ {Γ A} → Val Γ A → Nf Γ A
  quoteV {A = key} = atomK
  quoteV {A = ticket} = atomT
  quoteV {A = A ⇒ B} f = abs (quoteV {A = B} (f wk (reflect {A = A} (head vz))))

Env : Ctx → Ctx → Type
Env Γ Δ = ∀ {A} → Var Γ A → Val Δ A

fresh : ∀ {Γ} → Env Γ Γ
fresh {A = A} x = reflect {A = A} (head x)

extend : ∀ {Γ Δ A} → Env Γ Δ → Val Δ A → Env (Γ ▻ A) Δ
extend η a vz = a
extend η a (vs v) = η v

weakenEnv : ∀ {Γ Δ Θ} → Ren Δ Θ → Env Γ Δ → Env Γ Θ
weakenEnv r η {A} v = renV {A = A} r (η v)

eval : ∀ {Γ Δ A} → Term Γ A → Env Γ Δ → Val Δ A
eval (var v) η = η v
eval (lam b) η r a = eval b (extend (weakenEnv r η) a)
eval (app f a) η = eval f η idR (eval a η)

nf : ∀ {Γ A} → Term Γ A → Nf Γ A
nf {A = A} t = quoteV {A = A} (eval t fresh)
