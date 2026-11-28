{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionLambdaSubstitutions where

open import Cubical.Foundations.Prelude hiding (Sub)
import ConversionLambda
import ConversionLambdaNormal
import ConversionLambdaStructure
import ConversionLambdaSoundness
import ConversionLambdaEquations
import ConversionLambdaStability

module For {ℓ} (Base : Type ℓ) (Constant : ConversionLambda.Over.Sort Base → Type ℓ) where
  open ConversionLambdaNormal.For Base Constant
  open ConversionLambdaStructure.For Base Constant
  open ConversionLambdaSoundness.For Base Constant using (normalizes; rename-embed)
  open ConversionLambdaEquations.For Base Constant using (nf-invariant)
  open ConversionLambdaStability.For Base Constant using (normal-stable)

  private
    variable
      Γ Δ Θ Ξ : Ctx
      A : Sort

  -- Context maps whose components are canonical representatives.
  NSub : Ctx → Ctx → Type ℓ
  NSub Γ Δ = ∀ {C} → Var Γ C → Nf Δ C

  readSub : Sub Γ Δ → NSub Γ Δ
  readSub σ v = nf (σ v)

  writeSub : NSub Γ Δ → Sub Γ Δ
  writeSub σ v = embed (σ v)

  act : NSub Γ Δ → Nf Γ A → Nf Δ A
  act σ n = nf (substT (writeSub σ) (embed n))

  idN : NSub Γ Γ
  idN = readSub idS

  composeN : NSub Γ Δ → NSub Δ Θ → NSub Γ Θ
  composeN σ τ v = act τ (σ v)

  -- Normalizing a term first has the same result when a subsequent open
  -- substitution may itself create redexes at arbitrary higher types.
  act-normalize : (σ : NSub Γ Δ) (t : Term Γ A) →
    act σ (nf t) ≡ nf (substT (writeSub σ) t)
  act-normalize σ t = nf-invariant (subst-eq (writeSub σ) (eq-sym (normalizes t)))

  normalize-substitute : (σ : Sub Γ Δ) (t : Term Γ A) →
    act (readSub σ) (nf t) ≡ nf (substT σ t)
  normalize-substitute σ t = act-normalize (readSub σ) t ∙
    nf-invariant (pointwise-subst (λ v → eq-sym (normalizes (σ v))) t)

  act-variable : (σ : NSub Γ Δ) (v : Var Γ A) → act σ (nf (var v)) ≡ σ v
  act-variable σ v = act-normalize σ (var v) ∙ normal-stable (σ v)

  act-id : (n : Nf Γ A) → act idN n ≡ n
  act-id n = nf-invariant (pointwise-subst (λ v → eq-sym (normalizes (var v))) (embed n)) ∙
    cong nf (subst-id (embed n)) ∙ normal-stable n

  act-compose : (σ : NSub Γ Δ) (τ : NSub Δ Θ) (n : Nf Γ A) →
    act τ (act σ n) ≡ act (composeN σ τ) n
  act-compose σ τ n = act-normalize τ (substT (writeSub σ) (embed n)) ∙
    cong nf (subst-comp (writeSub σ) (writeSub τ) (embed n)) ∙
    nf-invariant (pointwise-subst (λ v → normalizes (substT (writeSub τ) (embed (σ v)))) (embed n))

  unit-left : (σ : NSub Γ Δ) → Path (NSub Γ Δ) (composeN idN σ) σ
  unit-left σ i v = act-variable σ v i

  unit-right : (σ : NSub Γ Δ) → Path (NSub Γ Δ) (composeN σ idN) σ
  unit-right σ i v = act-id (σ v) i

  associative : (σ : NSub Γ Δ) (τ : NSub Δ Θ) (υ : NSub Θ Ξ) →
    Path (NSub Γ Ξ) (composeN (composeN σ τ) υ) (composeN σ (composeN τ υ))
  associative σ τ υ i v = act-compose τ υ (σ v) i

  readSub-compose : (σ : Sub Γ Δ) (τ : Sub Δ Θ) →
    Path (NSub Γ Θ) (composeN (readSub σ) (readSub τ)) (readSub (λ v → substT τ (σ v)))
  readSub-compose σ τ i v = normalize-substitute τ (σ v) i

  -- Weakening and contraction are special cases. This also identifies the
  -- normalization-induced action with ordinary structural renaming of Nf.
  fromRen : Ren Γ Δ → NSub Γ Δ
  fromRen r = readSub (λ v → var (r v))

  act-rename : (r : Ren Γ Δ) (n : Nf Γ A) → act (fromRen r) n ≡ renNf r n
  act-rename r n =
    nf-invariant (pointwise-subst (λ v → eq-sym (normalizes (var (r v)))) (embed n)) ∙
    cong nf (sym (subst-rename r idS (embed n)) ∙ subst-id (rename r (embed n)) ∙ rename-embed r n) ∙
    normal-stable (renNf r n)

  normalize-rename : (r : Ren Γ Δ) (t : Term Γ A) → nf (rename r t) ≡ renNf r (nf t)
  normalize-rename r t =
    nf-invariant (rename-eq r (normalizes t)) ∙
    cong nf (rename-embed r (nf t)) ∙ normal-stable (renNf r (nf t))
