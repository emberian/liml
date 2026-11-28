{-# OPTIONS --cubical --safe --guardedness #-}
module PureLambdaStability where

open import Cubical.Foundations.Prelude hiding (Sub)
open import PureLambdaNormal
open import PureLambdaNfRenaming using (neId)
open import PureLambdaPER using (reflectRen)

private
  variable
    Γ : Ctx
    A B : Ty

-- Entering a binder during reification rebuilds the variable environment.
-- For the captured arguments this uses the naturality of reflection.
extendedFreshAt : (v : Var (Γ ▻ A) B) →
  extend (weakenEnv wk fresh) (reflect (head vz)) v ≡ fresh v
extendedFreshAt vz = refl
extendedFreshAt {B = B} (vs v) = reflectRen B wk (head v)

extendedFresh : ∀ {Γ A} → Path (Env (Γ ▻ A) (Γ ▻ A))
  (λ v → extend (weakenEnv wk (fresh {Γ})) (reflect {A = A} (head vz)) v) (λ v → fresh v)
extendedFresh i v = extendedFreshAt v i

-- Evaluation of a neutral returns its reflection, including when the neutral
-- has function type. Quoting any embedded normal form gives that form back.
mutual
  neutral-stable : (n : Ne Γ A) → eval (embedNe n) fresh ≡ reflect n
  neutral-stable (head x) = refl
  neutral-stable (firstN n) = cong fst (neutral-stable n)
  neutral-stable (secondN n) = cong snd (neutral-stable n)
  neutral-stable {A = B} (_·_ {A} n a) =
    cong (λ h → h idR (eval (embed a) fresh)) (neutral-stable n) ∙
    cong (reflect {A = B}) (cong₂ _·_ (neId n) (normal-stable a))

  normal-stable : (a : Nf Γ A) → nf (embed a) ≡ a
  normal-stable (atomK n) = cong atomK (neutral-stable n)
  normal-stable (atomT n) = cong atomT (neutral-stable n)
  normal-stable (pairN a b) = cong₂ pairN (normal-stable a) (normal-stable b)
  normal-stable {Γ = Γ} (abs {A} {B} b) = cong abs
    ((λ i → quoteV {A = B} (eval (embed b) (extendedFresh {Γ} {A} i))) ∙ normal-stable b)

normalization-idempotent : (t : Term Γ A) → nf (embed (nf t)) ≡ nf t
normalization-idempotent t = normal-stable (nf t)
