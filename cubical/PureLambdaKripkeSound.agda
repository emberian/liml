{-# OPTIONS --cubical --safe --guardedness #-}
module PureLambdaKripkeSound where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma.Base using (_×_)
import PureLambdaSyntax as L
import PureLambdaDenotation

-- A world map preserves the labels of free semantic variables. Including the
-- callable evidence in the environment lets lambda bodies run in any later world.
module Model {ℓ} (K T W : Type ℓ)
  (Node : W → (a : L.Ty) → PureLambdaDenotation.Model.Val K T a → Type ℓ)
  (K⁺ : W → K → Type ℓ) (T⁺ : W → T → Type ℓ) where
  module D = PureLambdaDenotation.Model K T

  record Hom (w v : W) : Type ℓ where
    constructor hom
    field run : ∀ {a x} → Node w a x → Node v a x
  open Hom public

  idH : ∀ {w} → Hom w w
  run idH n = n

  thenH : ∀ {w v z} → Hom w v → Hom v z → Hom w z
  run (thenH f g) n = run g (run f n)

  Local : (w : W) (a : L.Ty) → D.Val a → Type ℓ
  Local w L.key x = K⁺ w x
  Local w L.ticket x = T⁺ w x
  Local w (a L.⊗ b) p = Local w a (fst p) × Local w b (snd p)
  Local w (a L.⇒ b) f =
    (x : D.Val a) → (∀ {v} → Hom w v → Local v a x) → Local w b (f x)

  P : (w : W) (a : L.Ty) → D.Val a → Type ℓ
  P w a x = ∀ {v} → Hom w v → Local v a x

  Env⁺ : W → ∀ {Γ} → D.Env Γ → Type ℓ
  Env⁺ w {Γ} γ = ∀ {a} (n : L.Var Γ a) → P w a (γ n)

  weaken : ∀ {w v Γ} {γ : D.Env Γ} → Env⁺ w γ → Hom w v → Env⁺ v γ
  weaken η r n s = η n (thenH r s)

  extend⁺ : ∀ {w Γ a} {γ : D.Env Γ} {x : D.Val a} →
    Env⁺ w γ → P w a x → Env⁺ w (D.extend γ x)
  extend⁺ η h L.vz = h
  extend⁺ η h (L.vs n) = η n

  eval⁰ : ∀ {w Γ a} (t : L.Term Γ a) {γ : D.Env Γ} → Env⁺ w γ → Local w a (D.eval t γ)
  eval⁰ (L.var n) η = η n idH
  eval⁰ (L.lam b) η x h = eval⁰ b (extend⁺ η h)
  eval⁰ (L.app f t) {γ} η = eval⁰ f η (D.eval t γ) (λ r → eval⁰ t (weaken η r))
  eval⁰ (L.pairT t u) η = eval⁰ t η , eval⁰ u η
  eval⁰ (L.firstT t) η = fst (eval⁰ t η)
  eval⁰ (L.secondT t) η = snd (eval⁰ t η)

  eval⁺ : ∀ {w Γ a} (t : L.Term Γ a) {γ : D.Env Γ} → Env⁺ w γ → P w a (D.eval t γ)
  eval⁺ t η r = eval⁰ t (weaken η r)

  move : ∀ {w Γ a} (t : L.Term Γ a) {γ δ : D.Env Γ} (η : Env⁺ w γ) (ξ : Env⁺ w δ)
    (r : ∀ {b} (n : L.Var Γ b) → γ n ≡ δ n)
    (s : ∀ {b} (n : L.Var Γ b) → PathP (λ i → P w b (r n i)) (η n) (ξ n)) →
    PathP (λ i → Local w a (D.eval t (λ n → r n i))) (eval⁰ t η) (eval⁰ t ξ)
  move t η ξ r s i = eval⁰ t (λ n → s n i)

  ren⁰ : ∀ {w Γ Δ a} (r : L.Ren Γ Δ) (t : L.Term Γ a) {δ : D.Env Δ} (η : Env⁺ w δ) →
    PathP (λ i → Local w a (D.rename-eval r t δ i)) (eval⁰ (L.rename r t) η) (eval⁰ t (λ n → η (r n)))
  ren⁰ r (L.var n) η = refl
  ren⁰ {w} r (L.lam {B = b} t) {δ} η i x h =
    compPathP' {B = Local w b} (ren⁰ (L.liftR r) t (extend⁺ η h))
      (move t (λ n → extend⁺ η h (L.liftR r n)) (extend⁺ (λ n → η (r n)) h)
         (D.ren-extend r δ x) (λ { L.vz → refl ; (L.vs n) → refl })) i
  ren⁰ r (L.app f t) {δ} η i =
    ren⁰ r f η i (D.rename-eval r t δ i) (λ s → ren⁰ r t (weaken η s) i)
  ren⁰ r (L.pairT u v) η i = ren⁰ r u η i , ren⁰ r v η i
  ren⁰ r (L.firstT p) η i = fst (ren⁰ r p η i)
  ren⁰ r (L.secondT p) η i = snd (ren⁰ r p η i)

  sub⁰ : ∀ {w Γ Δ a} (θ : L.Sub Γ Δ) (t : L.Term Γ a) {δ : D.Env Δ} (η : Env⁺ w δ) →
    PathP (λ i → Local w a (D.substitution θ t δ i)) (eval⁰ (L.substT θ t) η)
                                                       (eval⁰ t (λ n → eval⁺ (θ n) η))
  sub⁰ θ (L.var n) η = refl
  sub⁰ {w} θ (L.lam {B = b} t) {δ} η i x h =
    compPathP' {B = Local w b} (sub⁰ (L.liftS θ) t (extend⁺ η h))
      (move t (λ n → eval⁺ (L.liftS θ n) (extend⁺ η h)) (extend⁺ (λ n → eval⁺ (θ n) η) h)
        (D.sub-extend θ δ x)
        (λ { L.vz → refl ; (L.vs n) → λ j s → ren⁰ L.wk (θ n) (weaken (extend⁺ η h) s) j })) i
  sub⁰ θ (L.app f t) {δ} η i =
    sub⁰ θ f η i (D.substitution θ t δ i) (λ s → sub⁰ θ t (weaken η s) i)
  sub⁰ θ (L.pairT u v) η i = sub⁰ θ u η i , sub⁰ θ v η i
  sub⁰ θ (L.firstT p) η i = fst (sub⁰ θ p η i)
  sub⁰ θ (L.secondT p) η i = snd (sub⁰ θ p η i)

  -- These lifts retain the chosen rename/substitution path while an argument
  -- is used by a semantic function at a later world.
  ren⁺ : ∀ {w Γ Δ a} (r : L.Ren Γ Δ) (t : L.Term Γ a) {δ : D.Env Δ} (η : Env⁺ w δ) →
    PathP (λ i → P w a (D.rename-eval r t δ i)) (eval⁺ (L.rename r t) η)
                                                        (eval⁺ t (λ n → η (r n)))
  ren⁺ r t η i s = ren⁰ r t (weaken η s) i

  sub⁺ : ∀ {w Γ Δ a} (θ : L.Sub Γ Δ) (t : L.Term Γ a) {δ : D.Env Δ} (η : Env⁺ w δ) →
    PathP (λ i → P w a (D.substitution θ t δ i)) (eval⁺ (L.substT θ t) η)
                                                      (eval⁺ t (λ n → eval⁺ (θ n) η))
  sub⁺ θ t η i s = sub⁰ θ t (weaken η s) i

  sound⁰ : ∀ {w Γ a} {t u : L.Term Γ a} (e : t L.≈ u) {γ : D.Env Γ} (η : Env⁺ w γ) →
    PathP (λ i → Local w a (D.sound e γ i)) (eval⁰ t η) (eval⁰ u η)
  sound⁰ L.eq-refl η = refl
  sound⁰ (L.eq-sym e) η i = sound⁰ e η (~ i)
  sound⁰ {w} {a = a} (L.eq-trans e d) η = compPathP' {B = Local w a} (sound⁰ e η) (sound⁰ d η)
  sound⁰ (L.eq-lam e) η i x h = sound⁰ e (extend⁺ η h) i
  sound⁰ (L.eq-app e d) {γ} η i = sound⁰ e η i (D.sound d γ i) (λ s → sound⁰ d (weaken η s) i)
  sound⁰ {w} {a = a} (L.eq-beta b t) {γ} η =
    compPathP' {B = Local w a}
      (move b (extend⁺ η (eval⁺ t η)) (λ n → eval⁺ (L.single t n) η)
        (D.single-extend t γ) (λ { L.vz → refl ; (L.vs n) → refl }))
      (λ i → sub⁰ (L.single t) b η (~ i))
  sound⁰ (L.eq-eta f) η i x h = ren⁰ L.wk f (extend⁺ η h) (~ i) x h
  sound⁰ (L.eq-pair e d) η i = sound⁰ e η i , sound⁰ d η i
  sound⁰ (L.eq-first e) η i = fst (sound⁰ e η i)
  sound⁰ (L.eq-second e) η i = snd (sound⁰ e η i)
  sound⁰ (L.eq-beta-first t u) η = refl
  sound⁰ (L.eq-beta-second t u) η = refl
  sound⁰ (L.eq-eta-pair t) η = refl

  sound⁺ : ∀ {w Γ a} {t u : L.Term Γ a} (e : t L.≈ u) {γ : D.Env Γ} (η : Env⁺ w γ) →
    PathP (λ i → P w a (D.sound e γ i)) (eval⁺ t η) (eval⁺ u η)
  sound⁺ e η i s = sound⁰ e (weaken η s) i
