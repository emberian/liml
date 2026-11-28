{-# OPTIONS --cubical --safe --guardedness #-}
module PureLambdaSyntax where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Sigma.Base using (_×_)

infixr 20 _⇒_
infixr 24 _⊗_
infixl 7 _▻_
infixl 10 _·_
infix 4 _≈_

data Ty : Type where
  key ticket : Ty
  _⇒_ : Ty → Ty → Ty
  _⊗_ : Ty → Ty → Ty

data Ctx : Type where
  ∅ : Ctx
  _▻_ : Ctx → Ty → Ctx

data Var : Ctx → Ty → Type where
  vz : ∀ {Γ A} → Var (Γ ▻ A) A
  vs : ∀ {Γ A B} → Var Γ A → Var (Γ ▻ B) A

data Term (Γ : Ctx) : Ty → Type where
  var : ∀ {A} → Var Γ A → Term Γ A
  lam : ∀ {A B} → Term (Γ ▻ A) B → Term Γ (A ⇒ B)
  app : ∀ {A B} → Term Γ (A ⇒ B) → Term Γ A → Term Γ B
  pairT : ∀ {A B} → Term Γ A → Term Γ B → Term Γ (A ⊗ B)
  firstT : ∀ {A B} → Term Γ (A ⊗ B) → Term Γ A
  secondT : ∀ {A B} → Term Γ (A ⊗ B) → Term Γ B

Ren : Ctx → Ctx → Type
Ren Γ Δ = ∀ {A} → Var Γ A → Var Δ A

idR : ∀ {Γ} → Ren Γ Γ
idR v = v

wk : ∀ {Γ A} → Ren Γ (Γ ▻ A)
wk = vs

thenR : ∀ {Γ Δ Θ} → Ren Γ Δ → Ren Δ Θ → Ren Γ Θ
thenR r s v = s (r v)

liftR : ∀ {Γ Δ A} → Ren Γ Δ → Ren (Γ ▻ A) (Δ ▻ A)
liftR r vz = vz
liftR r (vs v) = vs (r v)

rename : ∀ {Γ Δ A} → Ren Γ Δ → Term Γ A → Term Δ A
rename r (var v) = var (r v)
rename r (lam b) = lam (rename (liftR r) b)
rename r (app f a) = app (rename r f) (rename r a)
rename r (pairT a b) = pairT (rename r a) (rename r b)
rename r (firstT p) = firstT (rename r p)
rename r (secondT p) = secondT (rename r p)

Sub : Ctx → Ctx → Type
Sub Γ Δ = ∀ {A} → Var Γ A → Term Δ A

idS : ∀ {Γ} → Sub Γ Γ
idS = var

extendS : ∀ {Γ Δ A} → Sub Γ Δ → Term Δ A → Sub (Γ ▻ A) Δ
extendS θ a vz = a
extendS θ a (vs v) = θ v

single : ∀ {Γ A} → Term Γ A → Sub (Γ ▻ A) Γ
single = extendS idS

liftS : ∀ {Γ Δ A} → Sub Γ Δ → Sub (Γ ▻ A) (Δ ▻ A)
liftS θ vz = var vz
liftS θ (vs v) = rename wk (θ v)

substT : ∀ {Γ Δ A} → Sub Γ Δ → Term Γ A → Term Δ A
substT θ (var v) = θ v
substT θ (lam b) = lam (substT (liftS θ) b)
substT θ (app f a) = app (substT θ f) (substT θ a)
substT θ (pairT a b) = pairT (substT θ a) (substT θ b)
substT θ (firstT p) = firstT (substT θ p)
substT θ (secondT p) = secondT (substT θ p)

data _≈_ {Γ : Ctx} : ∀ {A} → Term Γ A → Term Γ A → Type where
  eq-refl : ∀ {A} {t : Term Γ A} → t ≈ t
  eq-sym : ∀ {A} {t u : Term Γ A} → t ≈ u → u ≈ t
  eq-trans : ∀ {A} {t u v : Term Γ A} → t ≈ u → u ≈ v → t ≈ v
  eq-lam : ∀ {A B} {b d : Term (Γ ▻ A) B} → b ≈ d → lam b ≈ lam d
  eq-app : ∀ {A B} {f h : Term Γ (A ⇒ B)} {a b : Term Γ A} → f ≈ h → a ≈ b → app f a ≈ app h b
  eq-beta : ∀ {A B} (b : Term (Γ ▻ A) B) (a : Term Γ A) → app (lam b) a ≈ substT (single a) b
  eq-eta : ∀ {A B} (f : Term Γ (A ⇒ B)) → f ≈ lam (app (rename wk f) (var vz))
  eq-pair : ∀ {A B} {a a′ : Term Γ A} {b b′ : Term Γ B} →
    a ≈ a′ → b ≈ b′ → pairT a b ≈ pairT a′ b′
  eq-first : ∀ {A B} {p q : Term Γ (A ⊗ B)} → p ≈ q → firstT p ≈ firstT q
  eq-second : ∀ {A B} {p q : Term Γ (A ⊗ B)} → p ≈ q → secondT p ≈ secondT q
  eq-beta-first : ∀ {A B} (a : Term Γ A) (b : Term Γ B) → firstT (pairT a b) ≈ a
  eq-beta-second : ∀ {A B} (a : Term Γ A) (b : Term Γ B) → secondT (pairT a b) ≈ b
  eq-eta-pair : ∀ {A B} (p : Term Γ (A ⊗ B)) → p ≈ pairT (firstT p) (secondT p)

mutual
  data Ne (Γ : Ctx) : Ty → Type where
    head : ∀ {A} → Var Γ A → Ne Γ A
    _·_ : ∀ {A B} → Ne Γ (A ⇒ B) → Nf Γ A → Ne Γ B
    firstN : ∀ {A B} → Ne Γ (A ⊗ B) → Ne Γ A
    secondN : ∀ {A B} → Ne Γ (A ⊗ B) → Ne Γ B

  data Nf (Γ : Ctx) : Ty → Type where
    atomK : Ne Γ key → Nf Γ key
    atomT : Ne Γ ticket → Nf Γ ticket
    abs : ∀ {A B} → Nf (Γ ▻ A) B → Nf Γ (A ⇒ B)
    pairN : ∀ {A B} → Nf Γ A → Nf Γ B → Nf Γ (A ⊗ B)

-- An eta-long form exposes the introduction determined by its arity.
-- Keeping the index free in unrollNf gives open terms a common view
-- without matching an indexed constructor against a fixed product.
NfBody : Ctx → Ty → Type
NfBody Γ key = Ne Γ key
NfBody Γ ticket = Ne Γ ticket
NfBody Γ (A ⇒ B) = Nf (Γ ▻ A) B
NfBody Γ (A ⊗ B) = Nf Γ A × Nf Γ B

unrollNf : ∀ {Γ A} → Nf Γ A → NfBody Γ A
unrollNf (atomK n) = n
unrollNf (atomT n) = n
unrollNf (abs b) = b
unrollNf (pairN a b) = a , b

rollNf : ∀ {Γ A} → NfBody Γ A → Nf Γ A
rollNf {A = key} = atomK
rollNf {A = ticket} = atomT
rollNf {A = A ⇒ B} = abs
rollNf {A = A ⊗ B} p = pairN (fst p) (snd p)

roll-unroll : ∀ {Γ A} (n : Nf Γ A) → rollNf (unrollNf n) ≡ n
roll-unroll (atomK n) = refl
roll-unroll (atomT n) = refl
roll-unroll (abs b) = refl
roll-unroll (pairN a b) = refl

mutual
  renNe : ∀ {Γ Δ A} → Ren Γ Δ → Ne Γ A → Ne Δ A
  renNe r (head v) = head (r v)
  renNe r (n · a) = renNe r n · renNf r a
  renNe r (firstN n) = firstN (renNe r n)
  renNe r (secondN n) = secondN (renNe r n)

  renNf : ∀ {Γ Δ A} → Ren Γ Δ → Nf Γ A → Nf Δ A
  renNf r (atomK n) = atomK (renNe r n)
  renNf r (atomT n) = atomT (renNe r n)
  renNf r (abs b) = abs (renNf (liftR r) b)
  renNf r (pairN a b) = pairN (renNf r a) (renNf r b)

mutual
  embedNe : ∀ {Γ A} → Ne Γ A → Term Γ A
  embedNe (head v) = var v
  embedNe (n · a) = app (embedNe n) (embed a)
  embedNe (firstN n) = firstT (embedNe n)
  embedNe (secondN n) = secondT (embedNe n)

  embed : ∀ {Γ A} → Nf Γ A → Term Γ A
  embed (atomK n) = embedNe n
  embed (atomT n) = embedNe n
  embed (abs b) = lam (embed b)
  embed (pairN a b) = pairT (embed a) (embed b)
