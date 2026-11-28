{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionLambdaInterpretationRenaming where

open import Cubical.Foundations.Prelude hiding (Sub)
import ConversionLambda
import ConversionLambdaInterpretation

module For {ℓ} (Base : Type ℓ) (Constant : ConversionLambda.Over.Sort Base → Type ℓ) where
  open ConversionLambda.Over Base
  open Language Constant
  module I = ConversionLambdaInterpretation.For Base Constant

  -- A relation at ground type may live in a different universe from
  -- the corresponding relation at arrow type. Use splitVar at a fixed
  -- result sort B by carrying a path to B and moving the variable and
  -- its witness together. At the requested variable the path is refl.
  splitVarL : ∀ {Γ A} (l : Sort → Level) (P : ∀ {B} → Var (Γ ▻ A) B → Type (l B)) →
    P top → (∀ {B} (w : Var Γ B) → P (pop w)) → ∀ {B} (v : Var (Γ ▻ A) B) → P v
  splitVarL {Γ} {A} l P t f {B} v =
    subst P (transportRefl v) (splitVar motive (along top t) (λ w → along (pop w) (f w)) v refl)
    where
    cast : ∀ {C} → (p : C ≡ B) → Var (Γ ▻ A) C → (i : I) → Var (Γ ▻ A) (p i)
    cast p w i = transp (λ j → Var (Γ ▻ A) (p (i ∧ j))) (~ i) w

    motive : ∀ {C} → Var (Γ ▻ A) C → Type (ℓ-max ℓ (l B))
    motive {C} w = (p : C ≡ B) → P {B} (cast p w i1)

    along : ∀ {C} (w : Var (Γ ▻ A) C) → P w → motive w
    along w pw p = transp (λ i → P (cast p w i)) i0 pw

  module Models {m n q} (F : Base → Type m) (G : Base → Type n) (R : (b : Base) → F b → G b → Type q)
                (k : ∀ {A} → Constant A → I.Val F A) (h : ∀ {A} → Constant A → I.Val G A)
                (kR : ∀ {A} (c : Constant A) → I.Relation.Related F G R A (k c) (h c)) where
    open I using (Val; Env; lookup)
    module M = I.Model F k
    module N = I.Model G h
    module Rel = I.Relation F G R
    open Rel using (Related; RelatedEnv; related-lookup; relLevel)
    private
      fund = Rel.fundamental k h kR

    rename-related : ∀ {Γ Δ A} (r : Ren Γ Δ) (t : Term Γ A)
      (ρ : Env F Γ) (σ : Env G Γ) (p : RelatedEnv Γ ρ σ)
      (δ : Env F Δ) (τ : Env G Δ) (d : RelatedEnv Δ δ τ)
      (f : ∀ {B} (v : Var Γ B) → lookup F (r v) δ ≡ lookup F v ρ)
      (g : ∀ {B} (v : Var Γ B) → lookup G (r v) τ ≡ lookup G v σ)
      (s : ∀ {B} (v : Var Γ B) → PathP (λ i → Related B (f v i) (g v i))
        (related-lookup (r v) δ τ d) (related-lookup v ρ σ p)) →
      PathP (λ i → Related A (M.rename-at r t ρ δ f i) (N.rename-at r t σ τ g i))
        (fund (rename r t) δ τ d) (fund t ρ σ p)
    rename-related r (var v) ρ σ p δ τ d f g s = s v
    rename-related r (con c) ρ σ p δ τ d f g s = refl
    rename-related {Γ} {Δ} r (lam {A} b) ρ σ p δ τ d f g s i x y z =
      rename-related (liftR r) b (ρ , x) (σ , y) (p , z) (δ , x) (τ , y) (d , z)
        fx gy (splitVarL relLevel
          (λ {B} (v : Var (Γ ▻ A) B) → PathP (λ j → Related B (fx v j) (gy v j))
            (related-lookup (liftR r v) (δ , x) (τ , y) (d , z))
            (related-lookup v (ρ , x) (σ , y) (p , z)))
          refl s) i
      where
      fx : ∀ {B} (v : Var (Γ ▻ A) B) →
        lookup F (liftR r v) (δ , x) ≡ lookup F v (ρ , x)
      fx = splitVar (λ {B} (v : Var (Γ ▻ A) B) → lookup F (liftR r v) (δ , x) ≡ lookup F v (ρ , x)) refl f

      gy : ∀ {B} (v : Var (Γ ▻ A) B) →
        lookup G (liftR r v) (τ , y) ≡ lookup G v (σ , y)
      gy = splitVar (λ {B} (v : Var (Γ ▻ A) B) → lookup G (liftR r v) (τ , y) ≡ lookup G v (σ , y)) refl g
    rename-related r (app b a) ρ σ p δ τ d f g s i =
      rename-related r b ρ σ p δ τ d f g s i (M.rename-at r a ρ δ f i) (N.rename-at r a σ τ g i)
        (rename-related r a ρ σ p δ τ d f g s i)

    weaken-related : ∀ {Γ A B} (t : Term Γ B) (ρ : Env F Γ) (σ : Env G Γ) (p : RelatedEnv Γ ρ σ)
      (x : Val F A) (y : Val G A) (r : Related A x y) →
      PathP (λ i → Related B (M.weaken {A = A} t ρ x i) (N.weaken {A = A} t σ y i))
        (fund (rename (wk {A = A}) t) (ρ , x) (σ , y) (p , r)) (fund t ρ σ p)
    weaken-related {A = A} t ρ σ p x y r =
      rename-related (wk {A = A}) t ρ σ p (ρ , x) (σ , y) (p , r) (λ v → refl) (λ v → refl) (λ v → refl)
