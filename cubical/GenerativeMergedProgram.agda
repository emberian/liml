{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeMergedProgram where

open import Cubical.Foundations.Prelude
import PureLambdaSyntax as L
import GenerativeTelescope as S
import GenerativeTelescopeSubstitution as Z
import GenerativeMergedReplay
import GenerativeWarrants
import GenerativeStructuralArity
import GenerativeWarrantStructural

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  open GenerativeWarrants.Model K T Answers using (module B; module D; WEnv; evalW)
  open GenerativeMergedReplay.Model K T Answers using (Run; module Family)
  open GenerativeStructuralArity.Model K T Answers using (sval)
  open GenerativeWarrantStructural.Model K T Answers using (subC)

  -- A receipt records which family was in force, the erased result, and
  -- that run's proof. Equality in this total space can carry higher data.
  Receipt : L.Ty → Type (ℓ-suc ℓ)
  Receipt a = Σ[ F ∈ (D.Val a → Type ℓ) ] Σ (D.Val a) F

  module Program {Γ a} {s : S.Tel Γ} {γ : D.Env Γ} {A : S.Ty Γ a} {t : L.Term Γ a}
    (d : S.Has s A t) where
    written : Run s γ → Receipt a
    written r = B.El (S.subTy σ A) δ , D.eval (L.substT σ t) δ , evalW (Z.substituteHas fit d) δ η
      where open Run r
    resumed : WEnv s γ → Receipt a
    resumed ξ = B.El A γ , D.eval t γ , evalW d γ ξ

    -- All three coordinates follow the written substitution and the actual
    -- clock/environment route supplied by the run.
    carries : (r : Run s γ) (ξ : WEnv s γ) → Run.Pays r ξ → written r ≡ resumed ξ
    carries r ξ paid i = (λ v → B.sub-family σ A δ γ q v i) , sval σ t δ γ q i ,
      subC {s = s} {u} σ fit d δ η γ ξ q paid i
      where open Run r

    module Many {k} (J : Type k) (runs : J → Run s γ) where
      open Family J runs using (Common)
      -- A merged snapshot runs an arbitrary authored computation. The
      -- comparison at every handoff must itself follow any paths in J.
      common-result : (z : Common) →
        Path (J → Receipt a) (λ j → written (runs j)) (λ _ → resumed (fst z))
      common-result (ξ , p) i j = carries (runs j) ξ (p j) i
