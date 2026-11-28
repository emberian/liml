{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSubstitutionPaths where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_; invEq)
open import Cubical.Foundations.Univalence using (pathToEquiv)
import PureLambdaSyntax as L
import PureLambdaStructure as St
import PureLambdaMixedCoherence
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as Z
import GenerativeVariableWarrants
import GenerativeWarrantInterpretation

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  open GenerativeWarrantInterpretation.Model K T Answers using (module W; module B; module D; Carries)
  open PureLambdaMixedCoherence.Model K T using (substitute-square)
  open GenerativeVariableWarrants.Model K T Answers using (sub-paid)

  module Action {Γ Δ} {s : G.Tel Γ} {r : G.Tel Δ} (σ : L.Sub Γ Δ) (fit : Z.SubFit s r σ) where
    -- Unpinned worlds can read each old slot by running its authored
    -- replacement. The receiver still supplies the warrants at its own cut.
    install : (δ : D.Env Δ) → W.WEnv r δ → W.WEnv s (D.subEnv σ δ)
    install δ η v = transport (B.sub-family σ (G.lookup s v) δ (D.subEnv σ δ) (λ _ → refl) (D.eval (σ v) δ))
      (W.evalW (fit v) δ η)

    payment : (δ : D.Env Δ) (η : W.WEnv r δ) →
      sub-paid {s = s} {u = r} σ fit {δ} η {D.subEnv σ δ} (install δ η) (λ _ → refl)
    payment δ η v = transport-filler (B.sub-family σ (G.lookup s v) δ (D.subEnv σ δ) (λ _ → refl) (D.eval (σ v) δ))
      (W.evalW (fit v) δ η)

    module Cut (δ : D.Env Δ) (η : W.WEnv r δ) (γ : D.Env Γ) (ξ : W.WEnv s γ)
      (q : B.EnvLine (D.subEnv σ δ) γ) where
      value : ∀ {a} (t : L.Term Γ a) → D.eval (L.substT σ t) δ ≡ D.eval t γ
      value t = D.substitution σ t δ ∙ cong (D.eval t) (λ i v → q v i)

      module At {a} {A : G.Ty Γ a} {t u : L.Term Γ a} (e : t L.≈ u) (h : G.Has s A t) (k : G.Has s A u) where
        -- A substituted equation is compared with the original one after
        -- following the actual clock track chosen by the incoming vat.
        square : Square (D.sound (St.subst-eq σ e) δ) (D.sound e γ) (value t) (value u)
        square i j = ((λ i → substitute-square σ e δ i j) ∙ (λ i → D.sound e (λ v → q v i) j)) i

        Line : ∀ {v} → G.Has s A v → Type ℓ
        Line {v} d = PathP (λ i → B.sub-family σ A δ γ q (value v i) i)
          (W.evalW (Z.substituteHas fit d) δ η) (W.evalW d γ ξ)

        Here = PathP (λ j → B.El (G.subTy σ A) δ (D.sound (St.subst-eq σ e) δ j))
          (W.evalW (Z.substituteHas fit h) δ η) (W.evalW (Z.substituteHas fit k) δ η)
        There = PathP (λ j → B.El A γ (D.sound e γ j)) (W.evalW h γ ξ) (W.evalW k γ ξ)

        -- Once both sides have the specified payments, moving a displayed
        -- conversion across the cut is invertible at every homotopy level.
        paths : Line h → Line k → Here ≃ There
        paths lh lk = pathToEquiv (λ i → PathP (λ j → B.sub-family σ A δ γ q (square i j) i) (lh i) (lk i))
