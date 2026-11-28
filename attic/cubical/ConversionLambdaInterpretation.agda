{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionLambdaInterpretation where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import ConversionLambda

module For {ℓ} (Base : Type ℓ) (Constant : ConversionLambda.Over.Sort Base → Type ℓ) where
  open ConversionLambda.Over Base
  open Language Constant

  Val : ∀ {m} → (Base → Type m) → Sort → Type m
  Val F (ground b) = F b
  Val F (A ⇒ B) = Val F A → Val F B

  Env : ∀ {m} → (Base → Type m) → Ctx → Type m
  Env F ε = Unit*
  Env F (Γ ▻ A) = Env F Γ × Val F A

  extend : ∀ {m} (F : Base → Type m) {Γ A} → Env F Γ → Val F A → Env F (Γ ▻ A)
  extend F ρ x = ρ , x

  lookup : ∀ {m} (F : Base → Type m) {Γ A} → Var Γ A → Env F Γ → Val F A
  lookup F top ρ = snd ρ
  lookup F (pop v) ρ = lookup F v (fst ρ)

  private
    tabulate : ∀ {m} (F : Base → Type m) (Γ : Ctx) → (∀ {A} → Var Γ A → Val F A) → Env F Γ
    tabulate F ε k = tt*
    tabulate F (Γ ▻ A) k = tabulate F Γ (λ v → k (pop v)) , k top

    lookup-tabulate : ∀ {m} (F : Base → Type m) {Γ A} (v : Var Γ A)
      (k : ∀ {B} → Var Γ B → Val F B) → lookup F v (tabulate F Γ k) ≡ k v
    lookup-tabulate F top k = refl
    lookup-tabulate F (pop v) k = lookup-tabulate F v (λ w → k (pop w))

  module Model {m} (F : Base → Type m) (meaning : ∀ {A} → Constant A → Val F A) where
    eval : ∀ {Γ A} → Term Γ A → Env F Γ → Val F A
    eval (var v) ρ = lookup F v ρ
    eval (con c) ρ = meaning c
    eval (lam b) ρ x = eval b (ρ , x)
    eval (app f a) ρ = eval f ρ (eval a ρ)

    -- Pointwise versions let a caller use its own representation of a
    -- context action and reduce directly under a binder.
    rename-at : ∀ {Γ Δ A} (r : Ren Γ Δ) (t : Term Γ A) (ρ : Env F Γ) (δ : Env F Δ) →
      (∀ {B} (v : Var Γ B) → lookup F (r v) δ ≡ lookup F v ρ) →
      eval (rename r t) δ ≡ eval t ρ
    rename-at r (var v) ρ δ p = p v
    rename-at r (con c) ρ δ p = refl
    rename-at {Γ} {Δ} r (lam {A} b) ρ δ p =
      funExt λ x → rename-at (liftR r) b (ρ , x) (δ , x)
        (splitVar (λ {B} (v : Var (Γ ▻ A) B) → lookup F (liftR r v) (δ , x) ≡ lookup F v (ρ , x))
          refl p)
    rename-at r (app f a) ρ δ p i = rename-at r f ρ δ p i (rename-at r a ρ δ p i)

    renEnv : ∀ {Γ Δ} → Ren Γ Δ → Env F Δ → Env F Γ
    renEnv {Γ} r δ = tabulate F Γ (λ v → lookup F (r v) δ)

    eval-rename : ∀ {Γ Δ A} (r : Ren Γ Δ) (t : Term Γ A) (δ : Env F Δ) →
      eval (rename r t) δ ≡ eval t (renEnv r δ)
    eval-rename r t δ = rename-at r t (renEnv r δ) δ
      (λ v → sym (lookup-tabulate F v (λ w → lookup F (r w) δ)))

    weaken : ∀ {Γ A B} (t : Term Γ B) (ρ : Env F Γ) (x : Val F A) →
      eval (rename (wk {A = A}) t) (ρ , x) ≡ eval t ρ
    weaken {A = A} t ρ x = rename-at (wk {A = A}) t ρ (ρ , x) (λ v → refl)

    subst-at : ∀ {Γ Δ A} (s : Sub Γ Δ) (t : Term Γ A) (ρ : Env F Γ) (δ : Env F Δ) →
      (∀ {B} (v : Var Γ B) → eval (s v) δ ≡ lookup F v ρ) →
      eval (substT s t) δ ≡ eval t ρ
    subst-at s (var v) ρ δ p = p v
    subst-at s (con c) ρ δ p = refl
    subst-at {Γ} s (lam {A} b) ρ δ p =
      funExt λ x → subst-at (liftS s) b (ρ , x) (δ , x)
        (splitVar (λ {B} (v : Var (Γ ▻ A) B) → eval (liftS s v) (δ , x) ≡ lookup F v (ρ , x))
          refl (λ v → weaken {A = A} (s v) δ x ∙ p v))
    subst-at s (app f a) ρ δ p i = subst-at s f ρ δ p i (subst-at s a ρ δ p i)

    subEnv : ∀ {Γ Δ} → Sub Γ Δ → Env F Δ → Env F Γ
    subEnv {Γ} s δ = tabulate F Γ (λ v → eval (s v) δ)

    eval-subst : ∀ {Γ Δ A} (s : Sub Γ Δ) (t : Term Γ A) (δ : Env F Δ) →
      eval (substT s t) δ ≡ eval t (subEnv s δ)
    eval-subst s t δ = subst-at s t (subEnv s δ) δ
      (λ v → sym (lookup-tabulate F v (λ w → eval (s w) δ)))

    invariant : ∀ {Γ A} {t u : Term Γ A} → t ≈ u → (ρ : Env F Γ) → eval t ρ ≡ eval u ρ
    invariant eq-refl ρ = refl
    invariant (eq-sym d) ρ = sym (invariant d ρ)
    invariant (eq-trans d e) ρ = invariant d ρ ∙ invariant e ρ
    invariant (eq-lam d) ρ = funExt λ x → invariant d (ρ , x)
    invariant (eq-app d e) ρ i = invariant d ρ i (invariant e ρ i)
    invariant {Γ} (eq-beta {A} b a) ρ = sym (subst-at (single a) b (ρ , eval a ρ) ρ
      (splitVar (λ {B} (v : Var (Γ ▻ A) B) → eval (single a v) ρ ≡ lookup F v (ρ , eval a ρ))
        refl (λ v → refl)))
    invariant (eq-eta {A} f) ρ = funExt λ x → cong (λ g → g x) (sym (weaken {A = A} f ρ x))

    -- Embedding an intrinsic path as a conversion certificate recovers
    -- its actual action on values, including its action on loops.
    invariant-path : ∀ {Γ A} {t u : Term Γ A} (ρ : Env F Γ) (p : t ≡ u) →
      invariant (subst (t ≈_) p eq-refl) ρ ≡ cong (λ v → eval v ρ) p
    invariant-path {t = t} ρ = J
      (λ u p → invariant (subst (t ≈_) p eq-refl) ρ ≡ cong (λ v → eval v ρ) p)
      (cong (λ e → invariant {t = t} {u = t} e ρ) (substRefl {B = t ≈_} eq-refl))

  module Relation {m n q} (F : Base → Type m) (G : Base → Type n)
                  (R : (b : Base) → F b → G b → Type q) where
    -- The relation level grows only where function inputs are quantified.
    -- Thus a ground proof is exactly the supplied witness, even when the
    -- models and their relation live in three different universes.
    relLevel : Sort → Level
    relLevel (ground _) = q
    relLevel (A ⇒ B) = ℓ-max m (ℓ-max n (ℓ-max (relLevel A) (relLevel B)))

    Related : (A : Sort) → Val F A → Val G A → Type (relLevel A)
    Related (ground b) = R b
    Related (A ⇒ B) f g = (x : Val F A) (y : Val G A) → Related A x y → Related B (f x) (g y)

    envLevel : Ctx → Level
    envLevel ε = q
    envLevel (Γ ▻ A) = ℓ-max (envLevel Γ) (relLevel A)

    RelatedEnv : (Γ : Ctx) → Env F Γ → Env G Γ → Type (envLevel Γ)
    RelatedEnv ε ρ σ = Unit*
    RelatedEnv (Γ ▻ A) ρ σ = RelatedEnv Γ (fst ρ) (fst σ) × Related A (snd ρ) (snd σ)

    related-lookup : ∀ {Γ A} (v : Var Γ A) (ρ : Env F Γ) (σ : Env G Γ) →
      RelatedEnv Γ ρ σ → Related A (lookup F v ρ) (lookup G v σ)
    related-lookup top ρ σ p = snd p
    related-lookup (pop v) ρ σ p = related-lookup v (fst ρ) (fst σ) (fst p)

    fundamental : (k : ∀ {A} → Constant A → Val F A) (h : ∀ {A} → Constant A → Val G A) →
      (∀ {A} (c : Constant A) → Related A (k c) (h c)) →
      ∀ {Γ A} (t : Term Γ A) (ρ : Env F Γ) (σ : Env G Γ) →
      RelatedEnv Γ ρ σ → Related A (Model.eval F k t ρ) (Model.eval G h t σ)
    fundamental k h cR (var v) ρ σ p = related-lookup v ρ σ p
    fundamental k h cR (con c) ρ σ p = cR c
    fundamental k h cR (lam b) ρ σ p x y r = fundamental k h cR b (ρ , x) (σ , y) (p , r)
    fundamental k h cR (app f a) ρ σ p =
      fundamental k h cR f ρ σ p (Model.eval F k a ρ) (Model.eval G h a σ) (fundamental k h cR a ρ σ p)
