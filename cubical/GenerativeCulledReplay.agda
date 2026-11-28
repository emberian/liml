{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeCulledReplay where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true)
import PureLambdaNormal as L
import PureLambdaDirected as P
import GenerativeTelescope as G
import GenerativeReadback as R
import GenerativeWarrantInterpretation
import GenerativeWarrantSupport as Sparse

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  open GenerativeWarrantInterpretation.Model K T Answers using (module W; module B; module D; Carries)
  open Sparse.Model K T Answers using (Sparse; restrict; eval; agrees)

  -- A checked rewrite and the arity environment may be retained at the
  -- cut. To reconstruct its result at the source key, supply only the
  -- surviving handle warrants at the arriving expression.
  module At {Γ a} {s : G.Tel Γ} {A : G.Ty Γ a} {t u}
    (e : t L.≈ u) (h : G.Has s A t) (k : G.Has s A u) where

    restored : (ρ : D.Env Γ) → Sparse s u ρ → B.El A ρ (D.eval t ρ)
    restored ρ paid = transport (λ i → B.El A ρ (D.sound e ρ (~ i))) (eval k ρ paid)

    faithful : Carries e h k → (ρ : D.Env Γ) (paid : Sparse s u ρ) (η : W.WEnv s ρ) →
      (∀ {b} (v : L.Var Γ b) (live : Sparse.uses u v ≡ true) → paid v live ≡ η v) →
      restored ρ paid ≡ W.evalW h ρ η
    faithful cert ρ paid η same = cong (transport (λ i → B.El A ρ (D.sound e ρ (~ i))))
      (agrees k ρ paid η same) ∙ fromPathP {A = λ i → B.El A ρ (D.sound e ρ (~ i))} (λ i → cert ρ η (~ i))

    -- Agreement on this finite support suffices, even when the two
    -- complete environments have unrelated warrants at all other slots.
    independent : Carries e h k → (ρ : D.Env Γ) (η ξ : W.WEnv s ρ) →
      (∀ {b} (v : L.Var Γ b) → Sparse.uses u v ≡ true → η v ≡ ξ v) → W.evalW h ρ η ≡ W.evalW h ρ ξ
    independent cert ρ η ξ same = sym (faithful cert ρ (restrict {s = s} u η) η (λ _ _ → refl))
      ∙ faithful cert ρ (restrict {s = s} u η) ξ same
