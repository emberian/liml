{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionLambdaSoundness where

open import Cubical.Foundations.Prelude hiding (Sub)
import ConversionLambda
import ConversionLambdaNormal
import ConversionLambdaStructure

module For {ℓ} (Base : Type ℓ) (Constant : ConversionLambda.Over.Sort Base → Type ℓ) where
  open ConversionLambdaNormal.For Base Constant
  open ConversionLambdaStructure.For Base Constant

  -- Glue each semantic value to the open source terms that realize it.
  -- At function type this includes every future context and realized argument.
  Realizes : ∀ {Γ} (A : Sort) → Term Γ A → Val Γ A → Type ℓ
  Realizes (ground _) t n = t ≈ embedNe n
  Realizes {Γ} (A ⇒ B) t f = ∀ {Δ} (r : Ren Γ Δ) (a : Term Δ A)
    {v : Val Δ A} → Realizes A a v → Realizes B (app (rename r t) a) (f r v)

  converted : ∀ {Γ} (A : Sort) {t u : Term Γ A} {v : Val Γ A}
    → t ≈ u → Realizes A u v → Realizes A t v
  converted (ground _) e h = eq-trans e h
  converted (A ⇒ B) e h r a s = converted B (eq-app (rename-eq r e) eq-refl) (h r a s)

  mutual
    rename-embedNe : ∀ {Γ Δ A} (r : Ren Γ Δ) (n : Ne Γ A)
      → rename r (embedNe n) ≡ embedNe (renNe r n)
    rename-embedNe r (head i) = refl
    rename-embedNe r (ncon c) = refl
    rename-embedNe r (n · a) = cong₂ app (rename-embedNe r n) (rename-embed r a)

    rename-embed : ∀ {Γ Δ A} (r : Ren Γ Δ) (n : Nf Γ A)
      → rename r (embed n) ≡ embed (renNf r n)
    rename-embed r (atom n) = rename-embedNe r n
    rename-embed r (abs n) = cong lam (rename-embed (liftR r) n)

  renamed : ∀ {Γ Δ} (A : Sort) (r : Ren Γ Δ) {t : Term Γ A} {v : Val Γ A}
    → Realizes A t v → Realizes A (rename r t) (renV {A = A} r v)
  renamed (ground _) r {v = v} h = eq-trans (rename-eq r h) (eq-path (rename-embedNe r v))
  renamed (A ⇒ B) r {t} h s a p =
    converted B (eq-app (eq-path (rename-comp r s t)) eq-refl) (h (thenR r s) a p)

  mutual
    reflect-realizes : ∀ {Γ} (A : Sort) (n : Ne Γ A) → Realizes A (embedNe n) (reflect n)
    reflect-realizes (ground _) n = eq-refl
    reflect-realizes (A ⇒ B) n r a {v} h =
      converted B (eq-app (eq-path (rename-embedNe r n)) (quote-realizes A a v h))
        (reflect-realizes B (renNe r n · quoteV {A = A} v))

    quote-realizes : ∀ {Γ} (A : Sort) (t : Term Γ A) (v : Val Γ A)
      → Realizes A t v → t ≈ embed (quoteV {A = A} v)
    quote-realizes (ground _) t v h = h
    quote-realizes (A ⇒ B) t v h = eq-trans (eq-eta t)
      (eq-lam (quote-realizes B (app (rename wk t) (var top)) _
        (h wk (var top) (reflect-realizes A (head top)))))

  ModelsEnv : ∀ {Γ Δ} → Sub Γ Δ → Env Γ Δ → Type ℓ
  ModelsEnv {Γ} θ η = ∀ {A} (i : Var Γ A) → Realizes A (θ i) (η i)

  extend-model : ∀ {Γ Δ Θ A} {θ : Sub Γ Δ} {η : Env Γ Δ}
    (r : Ren Δ Θ) {a : Term Θ A} {v : Val Θ A} → ModelsEnv θ η → Realizes A a v →
    ModelsEnv (extendS (λ i → rename r (θ i)) a) (extend (weakenEnv r η) v)
  extend-model {θ = θ} {η} r {a} {v} h s = splitVar
    (λ {C} i → Realizes C (extendS (λ i → rename r (θ i)) a i) (extend (weakenEnv r η) v i))
    s (λ {A} i → renamed A r (h i))

  fundamental : ∀ {Γ Δ A} (t : Term Γ A) {θ : Sub Γ Δ} {η : Env Γ Δ}
    → ModelsEnv θ η → Realizes A (substT θ t) (eval t η)
  fundamental (var v) h = h v
  fundamental {A = A} (con c) h = reflect-realizes A (ncon c)
  fundamental (lam {A} {B} b) {θ} {η} h r a {v} s = converted B
    (eq-trans (eq-beta (rename (liftR r) (substT (liftS θ) b)) a)
              (eq-path (mixed-beta θ r a b)))
    (fundamental b {θ = extendS (λ i → rename r (θ i)) a} {η = extend (weakenEnv r η) v}
      (extend-model {θ = θ} {η = η} r {a = a} {v = v} h s))
  fundamental (app {A} {B} f a) {θ} {η} h = converted B
    (eq-app (eq-path (sym (rename-id (substT θ f)))) eq-refl)
    (fundamental f {θ = θ} {η = η} h idR (substT θ a) {v = eval a η}
      (fundamental a {θ = θ} {η = η} h))

  -- The equality is the generated object-language βη congruence.
  normalizes : ∀ {Γ A} (t : Term Γ A) → t ≈ embed (nf t)
  normalizes {A = A} t = eq-trans (eq-path (sym (subst-id t)))
    (quote-realizes A (substT idS t) (eval t fresh)
      (fundamental t {θ = idS} {η = fresh} (λ {C} i → reflect-realizes C (head i))))

  readback-complete : ∀ {Γ A} (t u : Term Γ A) → nf t ≡ nf u → t ≈ u
  readback-complete t u p = eq-trans (normalizes t)
    (eq-trans (eq-path (cong embed p)) (eq-sym (normalizes u)))
