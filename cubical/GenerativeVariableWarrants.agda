{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeVariableWarrants where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaSyntax as L
import GenerativeTelescope as S
import GenerativeTelescopeSubstitution as Z
import GenerativeWarrants

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module W = GenerativeWarrants.Model K T Answers
  module B = W.B
  module D = B.D

  private
    variable
      Γ Δ : L.Ctx
      a b : L.Ty

  ren-paid : ∀ {s : S.Tel Γ} {u : S.Tel Δ} (r : L.Ren Γ Δ) (fit : Z.RenFit s u r)
    {δ : D.Env Δ} (η : W.WEnv u δ) {γ : D.Env Γ} (ξ : W.WEnv s γ)
    (q : B.EnvLine (D.renEnv r δ) γ) → Type ℓ
  ren-paid {s = s} {u} r fit {δ} η {γ} ξ q = ∀ {b} (v : L.Var _ b) →
    PathP (λ i → B.ren-family r (S.lookup s v) δ γ q (q v i) i)
      (W.evalW {s = u} {A = S.renTy r (S.lookup s v)} {t = L.var (r v)}
        (Z.retag (fit v) (S.var (r v))) δ η) (ξ v)

  sub-paid : ∀ {s : S.Tel Γ} {u : S.Tel Δ} (σ : L.Sub Γ Δ) (fit : Z.SubFit s u σ)
    {δ : D.Env Δ} (η : W.WEnv u δ) {γ : D.Env Γ} (ξ : W.WEnv s γ)
    (q : B.EnvLine (D.subEnv σ δ) γ) → Type ℓ
  sub-paid {s = s} {u} σ fit {δ} η {γ} ξ q = ∀ {b} (v : L.Var _ b) →
    PathP (λ i → B.sub-family σ (S.lookup s v) δ γ q (q v i) i)
      (W.evalW {s = u} {A = S.subTy σ (S.lookup s v)} {t = σ v} (fit v) δ η) (ξ v)

  WeakenW : Type ℓ
  WeakenW = ∀ {Δ a b} {u : S.Tel Δ} {A : S.Ty Δ a} {C : S.Ty Δ b} {t : L.Term Δ b}
    (d : S.Has u C t) (δ : D.Env Δ) (η : W.WEnv u δ)
    (x : D.Val a) (h : B.El A δ x) →
    PathP (λ i → W.wkLine C δ x (D.rename-eval L.wk t (D.extend δ x) i) i)
      (W.evalW {s = S.snoc u A} {A = S.wkTy C} {t = L.rename L.wk t}
        (Z.weaken {T = u} {A} {B = C} {t} d) (D.extend δ x) (W.extendW {s = u} {A} {δ} {x} η h)) (W.evalW d δ η)

  weak-paid : ∀ {u : S.Tel Δ} {A : S.Ty Δ a}
    (δ : D.Env Δ) (η : W.WEnv u δ) (x : D.Val a) (h : B.El A δ x) →
    ren-paid {s = u} {u = S.snoc u A} L.wk (Z.weakening {T = u} {A}) {D.extend δ x}
      (W.extendW {s = u} {A} {δ} {x} η h) {δ} η (λ _ → refl)
  weak-paid {u = u} {A} δ η x h v = _◁_ {A = λ i → W.wkLine C δ x (δ v) i} correction weakened
    where
    C = S.lookup u v
    Γ′ = S.snoc u A
    η′ : W.WEnv Γ′ (D.extend δ x)
    η′ = W.extendW {s = u} {A} {δ} {x} η h
    d : S.Has Γ′ (S.wkTy C) (L.var (L.vs v))
    d = S.var (L.vs v)
    correction : W.evalW (Z.retag refl d) (D.extend δ x) η′ ≡ η′ (L.vs v)
    correction = cong (λ (e : S.Has Γ′ (S.wkTy C) (L.var (L.vs v))) → W.evalW e (D.extend δ x) η′)
      (substRefl {B = λ U → S.Has Γ′ U (L.var (L.vs v))} d)
    weakened : PathP (λ i → W.wkLine C δ x (δ v) i) (η′ (L.vs v)) (η v)
    weakened i = transport-filler (sym (W.wkLine C δ x (δ v))) (η v) (~ i)

