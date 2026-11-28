{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSemanticBeta where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeReadback as R
import GenerativeTelescopeSubstitution as Z
import GenerativeWarrantRenaming
import GenerativeWarrantSubstitution
import GenerativePrincipalBeta
import GenerativeSingleWarrants
import GenerativeWarrants
import GenerativeWarrantInterpretation
import PureLambdaDenotation

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  open GenerativePrincipalBeta.Model K T Answers using (SingleCall; close-single; beta-from-single)
  open GenerativeWarrantRenaming.Model K T Answers using (weakenW)
  open GenerativeWarrantSubstitution.Model.Conditional K T Answers weakenW using (substW)
  open GenerativeSingleWarrants.Model K T Answers using (single-vars)
  open GenerativeWarrants.Model K T Answers using (extendW; evalW)
  open GenerativeWarrantInterpretation.Model K T Answers using (Carries)
  open PureLambdaDenotation.Model K T using (extend; eval; single-extend)

  single-call : SingleCall
  single-call {x = x} k d ρ η = close-single k d ρ η
    (substW (L.single x) (Z.singleMap k) d ρ η (extend ρ (eval x ρ))
      (extendW η (evalW k ρ η)) (λ v → sym (single-extend x ρ v)) (single-vars k ρ η))

  beta : ∀ {Γ a b} {s : G.Tel Γ} {A : G.Ty Γ a} {F : G.Ty (Γ L.▻ a) b} {body x}
    (V : G.Valid s) (F₀ : G.Form (G.snoc s A) F)
    (h : G.Has s (G.pi A F) (L.lam body)) (k : G.Has s A x) →
    Carries (L.eq-beta body x) (G.app F₀ h k) (R.apply-body V h k)
  beta = beta-from-single single-call
