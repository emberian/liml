{-# OPTIONS --cubical --safe --guardedness #-}
module PureLambdaDisplayedSound where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma.Base using (_×_)
import PureLambdaSyntax as L
import PureLambdaDenotation

-- Lift the actual denotation paths, including the under-binder substitution
-- paths used by beta and eta, into an arbitrary pair of displayed base types.
module Model {ℓ k} (K T : Type ℓ) (K⁺ : K → Type k) (T⁺ : T → Type k) where
  module D = PureLambdaDenotation.Model K T

  P : (a : L.Ty) → D.Val a → Type (ℓ-max ℓ k)
  P L.key = λ x → Lift {j = ℓ} (K⁺ x)
  P L.ticket = λ x → Lift {j = ℓ} (T⁺ x)
  P (a L.⊗ b) x = P a (fst x) × P b (snd x)
  P (a L.⇒ b) f = (x : D.Val a) → P a x → P b (f x)

  Env⁺ : ∀ {Γ} → D.Env Γ → Type (ℓ-max ℓ k)
  Env⁺ {Γ} γ = ∀ {a} (v : L.Var Γ a) → P a (γ v)

  extend⁺ : ∀ {Γ a} {γ : D.Env Γ} {x : D.Val a} → Env⁺ γ → P a x → Env⁺ (D.extend γ x)
  extend⁺ η y L.vz = y
  extend⁺ η y (L.vs v) = η v

  eval⁺ : ∀ {Γ a} (t : L.Term Γ a) {γ : D.Env Γ} → Env⁺ γ → P a (D.eval t γ)
  eval⁺ (L.var v) η = η v
  eval⁺ (L.lam b) η x y = eval⁺ b (extend⁺ η y)
  eval⁺ (L.app f t) {γ} η = eval⁺ f η (D.eval t γ) (eval⁺ t η)
  eval⁺ (L.pairT t u) η = eval⁺ t η , eval⁺ u η
  eval⁺ (L.firstT t) η = fst (eval⁺ t η)
  eval⁺ (L.secondT t) η = snd (eval⁺ t η)

  move : ∀ {Γ a} (t : L.Term Γ a) {γ δ : D.Env Γ} (η : Env⁺ γ) (ξ : Env⁺ δ)
    (r : ∀ {b} (v : L.Var Γ b) → γ v ≡ δ v)
    (s : ∀ {b} (v : L.Var Γ b) → PathP (λ i → P b (r v i)) (η v) (ξ v)) →
    PathP (λ i → P a (D.eval t (λ v → r v i))) (eval⁺ t η) (eval⁺ t ξ)
  move t η ξ r s i = eval⁺ t (λ v → s v i)

  ren⁺ : ∀ {Γ Δ a} (r : L.Ren Γ Δ) (t : L.Term Γ a) {δ : D.Env Δ} (η : Env⁺ δ) →
    PathP (λ i → P a (D.rename-eval r t δ i)) (eval⁺ (L.rename r t) η) (eval⁺ t (λ v → η (r v)))
  ren⁺ r (L.var v) η = refl
  ren⁺ r (L.lam {B = b} t) {δ} η i x y =
    compPathP' {B = P b} (ren⁺ (L.liftR r) t (extend⁺ η y))
      (move t (λ v → extend⁺ η y (L.liftR r v)) (extend⁺ (λ v → η (r v)) y)
         (D.ren-extend r δ x) (λ { L.vz → refl ; (L.vs v) → refl })) i
  ren⁺ r (L.app f t) {δ} η i = ren⁺ r f η i (D.rename-eval r t δ i) (ren⁺ r t η i)
  ren⁺ r (L.pairT t u) η i = ren⁺ r t η i , ren⁺ r u η i
  ren⁺ r (L.firstT t) η i = fst (ren⁺ r t η i)
  ren⁺ r (L.secondT t) η i = snd (ren⁺ r t η i)

  sub⁺ : ∀ {Γ Δ a} (θ : L.Sub Γ Δ) (t : L.Term Γ a) {δ : D.Env Δ} (η : Env⁺ δ) →
    PathP (λ i → P a (D.substitution θ t δ i)) (eval⁺ (L.substT θ t) η)
                                                        (eval⁺ t (λ v → eval⁺ (θ v) η))
  sub⁺ θ (L.var v) η = refl
  sub⁺ θ (L.lam {B = b} t) {δ} η i x y =
    compPathP' {B = P b} (sub⁺ (L.liftS θ) t (extend⁺ η y))
      (move t (λ v → eval⁺ (L.liftS θ v) (extend⁺ η y)) (extend⁺ (λ v → eval⁺ (θ v) η) y)
         (D.sub-extend θ δ x)
         (λ { L.vz → refl ; (L.vs v) → ren⁺ L.wk (θ v) (extend⁺ η y) })) i
  sub⁺ θ (L.app f t) {δ} η i = sub⁺ θ f η i (D.substitution θ t δ i) (sub⁺ θ t η i)
  sub⁺ θ (L.pairT t u) η i = sub⁺ θ t η i , sub⁺ θ u η i
  sub⁺ θ (L.firstT t) η i = fst (sub⁺ θ t η i)
  sub⁺ θ (L.secondT t) η i = snd (sub⁺ θ t η i)

  sound⁺ : ∀ {Γ a} {t u : L.Term Γ a} (e : t L.≈ u) {γ : D.Env Γ} (η : Env⁺ γ) →
    PathP (λ i → P a (D.sound e γ i)) (eval⁺ t η) (eval⁺ u η)
  sound⁺ L.eq-refl η = refl
  sound⁺ (L.eq-sym e) η i = sound⁺ e η (~ i)
  sound⁺ {a = a} (L.eq-trans e d) η = compPathP' {B = P a} (sound⁺ e η) (sound⁺ d η)
  sound⁺ (L.eq-lam e) η i x y = sound⁺ e (extend⁺ η y) i
  sound⁺ (L.eq-app e d) {γ} η i = sound⁺ e η i (D.sound d γ i) (sound⁺ d η i)
  sound⁺ {a = a} (L.eq-beta b t) {γ} η =
    compPathP' {B = P a}
      (move b (extend⁺ η (eval⁺ t η)) (λ v → eval⁺ (L.single t v) η)
        (D.single-extend t γ) (λ { L.vz → refl ; (L.vs v) → refl }))
      (λ i → sub⁺ (L.single t) b η (~ i))
  sound⁺ (L.eq-eta f) {γ} η i x y =
    ren⁺ L.wk f (extend⁺ η y) (~ i) x y
  sound⁺ (L.eq-pair e d) η i = sound⁺ e η i , sound⁺ d η i
  sound⁺ (L.eq-first e) η i = fst (sound⁺ e η i)
  sound⁺ (L.eq-second e) η i = snd (sound⁺ e η i)
  sound⁺ (L.eq-beta-first t u) η = refl
  sound⁺ (L.eq-beta-second t u) η = refl
  sound⁺ (L.eq-eta-pair t) η = refl
