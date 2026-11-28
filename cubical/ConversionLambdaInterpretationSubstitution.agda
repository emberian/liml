{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionLambdaInterpretationSubstitution where

open import Cubical.Foundations.Prelude hiding (Sub)
import ConversionLambda
import ConversionLambdaInterpretation
import ConversionLambdaInterpretationRenaming
import RelationPathOps

module For {ℓ} (Base : Type ℓ) (Constant : ConversionLambda.Over.Sort Base → Type ℓ) where
  open ConversionLambda.Over Base
  open Language Constant
  module I = ConversionLambdaInterpretation.For Base Constant
  module Renaming = ConversionLambdaInterpretationRenaming.For Base Constant
  open I using (Val; Env; lookup)

  module Models {m n ℓr} (F : Base → Type m) (G : Base → Type n)
                (R : (b : Base) → F b → G b → Type ℓr)
                (k : ∀ {A} → Constant A → Val F A)
                (h : ∀ {A} → Constant A → Val G A)
                (kR : ∀ {A} (c : Constant A) → I.Relation.Related F G R A (k c) (h c)) where
    private
      module M = I.Model F k
      module N = I.Model G h
      module Rel = I.Relation F G R
      module W = Renaming.Models F G R k h kR
      open Rel using (Related; RelatedEnv; related-lookup; relLevel)
      fund = Rel.fundamental k h kR

    -- A substitution assigns a term to each variable. Require the two
    -- evaluations of each assigned term to agree with lookup, together
    -- with a line between the witnesses over those two agreements.
    subst-related : ∀ {Γ Δ A} (s : Sub Γ Δ) (t : Term Γ A)
      (ρ : Env F Γ) (σ : Env G Γ) (r : RelatedEnv Γ ρ σ)
      (δ : Env F Δ) (τ : Env G Δ) (d : RelatedEnv Δ δ τ)
      (p : ∀ {B} (v : Var Γ B) → M.eval (s v) δ ≡ lookup F v ρ)
      (q : ∀ {B} (v : Var Γ B) → N.eval (s v) τ ≡ lookup G v σ)
      (pq : ∀ {B} (v : Var Γ B) →
        PathP (λ i → Related B (p v i) (q v i)) (fund (s v) δ τ d) (related-lookup v ρ σ r)) →
      PathP (λ i → Related A (M.subst-at s t ρ δ p i) (N.subst-at s t σ τ q i))
        (fund (substT s t) δ τ d) (fund t ρ σ r)
    subst-related s (var v) ρ σ r δ τ d p q pq = pq v
    subst-related s (con c) ρ σ r δ τ d p q pq = refl
    subst-related s (app f a) ρ σ r δ τ d p q pq i =
      subst-related s f ρ σ r δ τ d p q pq i
        (M.subst-at s a ρ δ p i) (N.subst-at s a σ τ q i)
        (subst-related s a ρ σ r δ τ d p q pq i)
    subst-related {Γ} {Δ} s (lam {A} b) ρ σ r δ τ d p q pq i x y xy =
      subst-related (liftS s) b (ρ , x) (σ , y) (r , xy) (δ , x) (τ , y) (d , xy)
        px qy under-binder i
      where
      px : ∀ {B} (v : Var (Γ ▻ A) B) → M.eval (liftS s v) (δ , x) ≡ lookup F v (ρ , x)
      px = splitVar (λ {B} (v : Var (Γ ▻ A) B) → M.eval (liftS s v) (δ , x) ≡ lookup F v (ρ , x))
        refl (λ v → M.weaken {A = A} (s v) δ x ∙ p v)

      qy : ∀ {B} (v : Var (Γ ▻ A) B) → N.eval (liftS s v) (τ , y) ≡ lookup G v (σ , y)
      qy = splitVar (λ {B} (v : Var (Γ ▻ A) B) → N.eval (liftS s v) (τ , y) ≡ lookup G v (σ , y))
        refl (λ v → N.weaken {A = A} (s v) τ y ∙ q v)

      Line : ∀ {B} (v : Var (Γ ▻ A) B) → Type (relLevel B)
      Line {B} v = PathP (λ j → Related B (px v j) (qy v j))
        (fund (liftS s v) (δ , x) (τ , y) (d , xy))
        (related-lookup v (ρ , x) (σ , y) (r , xy))

      inherited : ∀ {B} (v : Var Γ B) → Line (pop v)
      inherited {B} v = RelationPathOps.compose (Related B)
        (M.weaken {A = A} (s v) δ x) (p v)
        (N.weaken {A = A} (s v) τ y) (q v)
        (W.weaken-related {A = A} (s v) δ τ d x y xy) (pq v)

      under-binder : ∀ {B} (v : Var (Γ ▻ A) B) → Line v
      under-binder = Renaming.splitVarL relLevel Line refl inherited

    beta-related : ∀ {Γ A B} (b : Term (Γ ▻ A) B) (a : Term Γ A)
      (ρ : Env F Γ) (σ : Env G Γ) (r : RelatedEnv Γ ρ σ) →
      PathP (λ i → Related B (M.invariant (eq-beta b a) ρ i) (N.invariant (eq-beta b a) σ i))
        (fund (app (lam b) a) ρ σ r) (fund (substT (single a) b) ρ σ r)
    beta-related {Γ} {A} b a ρ σ r i =
      subst-related (single a) b (ρ , M.eval a ρ) (σ , N.eval a σ) (r , fund a ρ σ r)
        ρ σ r p q related-single (~ i)
      where
      p : ∀ {B} (v : Var (Γ ▻ A) B) → M.eval (single a v) ρ ≡ lookup F v (ρ , M.eval a ρ)
      p = splitVar (λ {B} (v : Var (Γ ▻ A) B) → M.eval (single a v) ρ ≡ lookup F v (ρ , M.eval a ρ))
        refl (λ v → refl)
      q : ∀ {B} (v : Var (Γ ▻ A) B) → N.eval (single a v) σ ≡ lookup G v (σ , N.eval a σ)
      q = splitVar (λ {B} (v : Var (Γ ▻ A) B) → N.eval (single a v) σ ≡ lookup G v (σ , N.eval a σ))
        refl (λ v → refl)

      Line : ∀ {B} (v : Var (Γ ▻ A) B) → Type (relLevel B)
      Line {B} v = PathP (λ j → Related B (p v j) (q v j)) (fund (single a v) ρ σ r)
        (related-lookup v (ρ , M.eval a ρ) (σ , N.eval a σ) (r , fund a ρ σ r))

      related-single : ∀ {B} (v : Var (Γ ▻ A) B) → Line v
      related-single = Renaming.splitVarL relLevel Line refl (λ v → refl)
