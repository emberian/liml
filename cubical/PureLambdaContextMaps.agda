{-# OPTIONS --cubical --safe --guardedness #-}
module PureLambdaContextMaps where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Sigma.Base using (_×_)
open import PureLambdaNormal
open import PureLambdaStructure
open import PureLambdaSoundness using (normalizes)
open import PureLambdaEquations using (nf-invariant)
open import PureLambdaStability using (normal-stable)
open import PureLambdaSubstitutions

private
  variable
    Γ Δ Θ : Ctx
    A : Ty

extendN : NSub Γ Δ → Nf Δ A → NSub (Γ ▻ A) Δ
extendN σ a vz = a
extendN σ a (vs v) = σ v

singleN : Nf Γ A → NSub (Γ ▻ A) Γ
singleN = extendN idN

liftN : {A : Ty} → NSub Γ Δ → NSub (Γ ▻ A) (Δ ▻ A)
liftN {A = A} σ = readSub (liftS {A = A} (writeSub σ))

-- Maps into an extended telescope are determined by their restriction
-- and the image of its newest variable. The newest image can be open.
restriction : NSub (Γ ▻ A) Δ → NSub Γ Δ
restriction σ v = σ (vs v)

extension-eta : (σ : NSub (Γ ▻ A) Δ) →
  Path (NSub (Γ ▻ A) Δ) (extendN (restriction σ) (σ vz)) σ
extension-eta {Γ = Γ} {A = A} σ i v = at-var v i
  where
    at-var : ∀ {C} (v : Var (Γ ▻ A) C) → extendN (restriction σ) (σ vz) v ≡ σ v
    at-var vz = refl
    at-var (vs v) = refl

comprehension : NSub (Γ ▻ A) Δ ≃ (NSub Γ Δ × Nf Δ A)
comprehension {Γ = Γ} {A = A} {Δ = Δ} = isoToEquiv
  (iso {A = NSub (Γ ▻ A) Δ} {B = NSub Γ Δ × Nf Δ A}
    (λ σ → restriction σ , σ vz) (λ p → extendN (fst p) (snd p))
    (λ _ → refl) extension-eta)

single-source : (a : Nf Γ A) → ∀ {C} (v : Var (Γ ▻ A) C) →
  single (embed a) v ≈ writeSub (singleN a) v
single-source a vz = eq-refl
single-source a (vs v) = normalizes (var v)

private
  read-single : (a : Nf Γ A) → Path (NSub (Γ ▻ A) Γ)
    (readSub (single (embed a))) (singleN a)
  read-single a i v = (nf-invariant (single-source a v) ∙ normal-stable (singleN a v)) i

  read-extend : (σ : NSub Γ Δ) (a : Nf Δ A) → Path (NSub (Γ ▻ A) Δ)
    (readSub (extendS (writeSub σ) (embed a))) (extendN σ a)
  read-extend {Γ = Γ} {A = A} σ a i v = at-var v i
    where
      at-var : ∀ {C} (v : Var (Γ ▻ A) C) →
        nf (extendS (writeSub σ) (embed a) v) ≡ extendN σ a v
      at-var vz = normal-stable a
      at-var (vs v) = normal-stable (σ v)

  read-lift : (σ : Sub Γ Δ) → Path (NSub (Γ ▻ A) (Δ ▻ A))
    (readSub (liftS σ)) (liftN (readSub σ))
  read-lift {Γ = Γ} {A = A} σ i v = at-var v i
    where
      at-var : ∀ {C} (v : Var (Γ ▻ A) C) →
        nf (liftS σ v) ≡ liftN (readSub σ) v
      at-var vz = refl
      at-var (vs v) = nf-invariant (rename-eq wk (normalizes (σ v)))

extend-compose : (σ : NSub Γ Δ) (a : Nf Δ A) (τ : NSub Δ Θ) →
  Path (NSub (Γ ▻ A) Θ) (composeN (extendN σ a) τ) (extendN (composeN σ τ) (act τ a))
extend-compose {Γ = Γ} {A = A} σ a τ i v = at-var v i
  where
    at-var : ∀ {C} (v : Var (Γ ▻ A) C) →
      act τ (extendN σ a v) ≡ extendN (composeN σ τ) (act τ a) v
    at-var vz = refl
    at-var (vs v) = refl

lift-idN : Path (NSub (Γ ▻ A) (Γ ▻ A)) (liftN idN) idN
lift-idN = sym (read-lift idS) ∙ (λ i v → cong nf (lift-idS v) i)

lift-compose : (σ : NSub Γ Δ) (τ : NSub Δ Θ) → Path (NSub (Γ ▻ A) (Θ ▻ A))
  (composeN (liftN σ) (liftN τ)) (liftN (composeN σ τ))
lift-compose σ τ =
  readSub-compose (liftS (writeSub σ)) (liftS (writeSub τ)) ∙
  (λ i v → cong nf (lift-sub-comp (writeSub σ) (writeSub τ) v) i) ∙
  read-lift (λ v → substT (writeSub τ) (writeSub σ v))

lift-then-single : (σ : NSub Γ Δ) (a : Nf Δ A) → Path (NSub (Γ ▻ A) Δ)
  (composeN (liftN σ) (singleN a)) (extendN σ a)
lift-then-single σ a =
  (λ i {C} v → composeN (liftN σ) (read-single a (~ i)) {C} v) ∙
  readSub-compose (liftS (writeSub σ)) (single (embed a)) ∙
  (λ i v → cong nf (under-beta-var (writeSub σ) (embed a) v) i) ∙
  read-extend σ a

substitution-square : (a : Nf Γ A) (σ : NSub Γ Δ) → Path (NSub (Γ ▻ A) Δ)
  (composeN (singleN a) σ) (composeN (liftN σ) (singleN (act σ a)))
substitution-square a σ = extend-compose idN a σ ∙
  (λ i {C} v → extendN (unit-left σ i) (act σ a) {C} v) ∙
  sym (lift-then-single σ (act σ a))
