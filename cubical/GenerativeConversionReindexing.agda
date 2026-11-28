{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeConversionReindexing where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_; invEq)
import PureLambdaSyntax as L
import PureLambdaStructure as St
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as Z
import GenerativeVariableWarrants
import GenerativeSubstitutionPaths
import GenerativeWarrantInterpretation
import GenerativeWarrantStructural

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  open GenerativeWarrantInterpretation.Model K T Answers using (module W; module B; module D; Carries)
  open GenerativeVariableWarrants.Model K T Answers using (sub-paid)
  open GenerativeWarrantStructural.Model K T Answers using (substW)

  module Map {Γ Δ} {s : G.Tel Γ} {r : G.Tel Δ} (σ : L.Sub Γ Δ) (fit : Z.SubFit s r σ) where
    open GenerativeSubstitutionPaths.Model.Action K T Answers {s = s} {r} σ fit using (install; payment; module Cut)

    module Program {a} {A : G.Ty Γ a} {t u : L.Term Γ a} (e : t L.≈ u) (h : G.Has s A t) (k : G.Has s A u) where
      -- A supplied cut can have any world and any retained clock path.
      -- Each substituted slot must discharge its corresponding warrant.
      at-cut : (δ : D.Env Δ) (η : W.WEnv r δ) (γ : D.Env Γ) (ξ : W.WEnv s γ)
        (q : B.EnvLine (D.subEnv σ δ) γ) → sub-paid {s = s} {u = r} σ fit {δ} η {γ} ξ q →
        Cut.At.Here δ η γ ξ q e h k ≃ Cut.At.There δ η γ ξ q e h k
      at-cut δ η γ ξ q pay = Cut.At.paths δ η γ ξ q e h k
        (substW σ fit h δ η γ ξ q pay) (substW σ fit k δ η γ ξ q pay)

      -- At the map's own cut its authored entries compute the payments
      -- themselves, so every supplied source conversion has a pullback.
      reindex : Carries e h k → Carries (St.subst-eq σ e) (Z.substituteHas fit h) (Z.substituteHas fit k)
      reindex cert δ η = invEq (at-cut δ η (D.subEnv σ δ) (install δ η) (λ _ → refl) (payment δ η))
        (cert (D.subEnv σ δ) (install δ η))
