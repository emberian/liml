{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeAtCoherence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSet→SquareP)
import PureLambdaSyntax as L
import GenerativeTelescope as S
import GenerativeTelescopeActions as C
import GenerativeWarrants
import GenerativeFamilyChart

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module F = GenerativeFamilyChart.Model K T Answers
  module W = GenerativeWarrants.Model K T Answers
  module B = F.B
  module D = F.D
  module G = F.G

  at-edge : ∀ {w Γ a b} (A : S.Ty (Γ L.▻ a) b) (s : L.Term Γ a) {ρ : D.Env Γ} (η : G.Env⁺ w ρ) →
    Path (F.Graph w b) (F.tagged (S.atTy A s) η) (F.tagged A (G.extend⁺ η (G.eval⁺ s η)))
  at-edge A s {ρ} η i = (λ v → W.atLine A s ρ v i) , F.sub (L.single s) A η (G.extend⁺ η (G.eval⁺ s η))
    (λ z → sym (D.single-extend s ρ z)) (λ { L.vz → refl ; (L.vs _) → refl }) i

  wk-edge : ∀ {w Γ a b} (A : S.Ty Γ a) {ρ : D.Env Γ} (η : G.Env⁺ w ρ)
    (x : D.Val b) (h : G.P w b x) →
    Path (F.Graph w a) (F.tagged (S.wkTy {b = b} A) (G.extend⁺ {a = b} {x = x} η h)) (F.tagged A η)
  wk-edge {b = b} A {ρ} η x h i = (λ v → W.wkLine A ρ x v i) , F.ren L.wk A (G.extend⁺ {a = b} {x = x} η h) η
    (λ _ → refl) (λ _ → refl) i

  at-square : ∀ {Γ a b} (A : S.Ty (Γ L.▻ a) b) {t u : L.Term Γ a} (e : t L.≈ u)
    (ρ : D.Env Γ) (v : D.Val b) →
    Square (B.convert-family (C.at-cong e A) ρ v)
      (λ i → B.El A (D.extend ρ (D.sound e ρ i)) v)
      (W.atLine A t ρ v) (W.atLine A u ρ v)
  at-square {Γ} {a} {b} A {t} {u} e ρ v i j = fst (square i j) v
    where
    w : F.H.C.World
    w = Γ , ρ
    η : G.Env⁺ w ρ
    η = F.H.context ρ

    square = isSet→SquareP (λ _ _ → F.graphSet w b)
      (λ i → (λ v → B.convert-family (C.at-cong e A) ρ v i) , F.conv (C.at-cong e A) η i)
      (λ i → B.El A (D.extend ρ (D.sound e ρ i)) , F.chart A (G.extend⁺ η (G.sound⁺ e η i)))
      (at-edge A t η) (at-edge A u η)
