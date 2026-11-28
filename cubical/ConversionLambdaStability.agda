{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionLambdaStability where

open import Cubical.Foundations.Prelude hiding (Sub)
import ConversionLambda
import ConversionLambdaNormal
import ConversionLambdaNfRenaming
import ConversionLambdaPER

module For {ℓ} (Base : Type ℓ) (Constant : ConversionLambda.Over.Sort Base → Type ℓ) where
  open ConversionLambdaNormal.For Base Constant
  open ConversionLambdaNfRenaming.For Base Constant using (neId)
  open ConversionLambdaPER.For Base Constant using (reflectRen)

  private
    variable
      Γ : Ctx
      A B : Sort

  -- Entering a binder during reification rebuilds the variable environment.
  -- For the captured arguments this uses the naturality of reflection.
  extendedFreshAt : (v : Var (Γ ▻ A) B) →
    extend (weakenEnv wk fresh) (reflect (head top)) v ≡ fresh v
  extendedFreshAt {Γ = Γ} {A = A} = splitVar
    (λ v → extend (weakenEnv wk (fresh {Γ})) (reflect {A = A} (head top)) v ≡ fresh v)
    refl (λ {B} v → reflectRen B wk (head v))

  extendedFresh : ∀ {Γ A} → Path (Env (Γ ▻ A) (Γ ▻ A))
    (λ v → extend (weakenEnv wk (fresh {Γ})) (reflect {A = A} (head top)) v) (λ v → fresh v)
  extendedFresh i v = extendedFreshAt v i

  -- Evaluation of a neutral returns its reflection, including when the neutral
  -- has function type. Quoting any embedded normal form gives that form back.
  mutual
    neutral-stable : (n : Ne Γ A) → eval (embedNe n) fresh ≡ reflect n
    neutral-stable (ncon c) = refl
    neutral-stable (head x) = refl
    neutral-stable {A = B} (_·_ {A} n a) =
      cong (λ h → h idR (eval (embed a) fresh)) (neutral-stable n) ∙
      cong (reflect {A = B}) (cong₂ _·_ (neId n) (normal-stable a))

    normal-stable : (a : Nf Γ A) → nf (embed a) ≡ a
    normal-stable (atom n) = cong atom (neutral-stable n)
    normal-stable {Γ = Γ} (abs {A} {B} b) = cong abs
      ((λ i → quoteV {A = B} (eval (embed b) (extendedFresh {Γ} {A} i))) ∙ normal-stable b)

  normalization-idempotent : (t : Term Γ A) → nf (embed (nf t)) ≡ nf t
  normalization-idempotent t = normal-stable (nf t)

  -- Both the context and result sort may change during a comparison.
  -- Reading back an embedded dependent path recovers that very path,
  -- including loops of constants and the terms that enclose them.
  module Across (contexts : I → Ctx) (sorts : I → Sort) where
    Raw : I → Type ℓ
    Raw i = Term (contexts i) (sorts i)
    Normal : I → Type ℓ
    Normal i = Nf (contexts i) (sorts i)

    read-path : {m : Normal i0} {n : Normal i1} →
      PathP Raw (embed m) (embed n) → PathP Normal m n
    read-path {m} {n} p = transport (λ i → PathP Normal (normal-stable m i) (normal-stable n i))
                                    (λ j → nf (p j))

    recover-path : {m : Normal i0} {n : Normal i1} (p : PathP Normal m n) →
      read-path {m} {n} (λ i → embed (p i)) ≡ p
    recover-path {m} {n} p = fromPathP {A = λ i → PathP Normal (normal-stable m i) (normal-stable n i)}
                                       (λ i j → normal-stable (p j) i)

  read-normal-path : {m n : Nf Γ A} → embed m ≡ embed n → m ≡ n
  read-normal-path {Γ} {A} {m} {n} = Across.read-path (λ _ → Γ) (λ _ → A) {m} {n}

  recover-normal-path : {m n : Nf Γ A} (p : m ≡ n) →
    read-normal-path {m = m} {n} (cong embed p) ≡ p
  recover-normal-path {Γ} {A} {m} {n} = Across.recover-path (λ _ → Γ) (λ _ → A) {m} {n}
