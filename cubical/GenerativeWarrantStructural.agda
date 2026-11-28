{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeWarrantStructural where

open import Cubical.Foundations.Prelude
import PureLambdaSyntax as L
import GenerativeTelescope as S
import GenerativeTelescopeSubstitution as Z
import GenerativeReplayPayments
import GenerativeStructuralArity
import GenerativeWarrants
import GenerativeWarrantRenaming
import GenerativeWarrantSubstitution

-- Renaming proves weakening at every authored type, including dependent
-- functions. Substitution uses that theorem at each older variable under a
-- new binder. Both preserve the entire warrant along the denotational path.
module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  open GenerativeWarrantRenaming.Model K T Answers public using (renC; renameW; weakenW)
  open GenerativeWarrantSubstitution.Model K T Answers using (module Conditional)
  open Conditional weakenW public using (subC; substW)

  open GenerativeWarrants.Model K T Answers using (module B; module D; WEnv; evalW)
  open GenerativeStructuralArity.Model K T Answers using (sval)
  open GenerativeReplayPayments.Model K T Answers using () renaming (module Replay to Payments)

  module Replay {Γ Δ} {s : S.Tel Γ} {u : S.Tel Δ} (σ : L.Sub Γ Δ) (fit : Z.SubFit s u σ)
    (δ : D.Env Δ) (η : WEnv u δ) (γ : D.Env Γ) (q : B.EnvLine (D.subEnv σ δ) γ) where
    open Payments {s = s} {u} σ fit δ η γ q public using (Pays; canonical; pinned; growing)

    All : WEnv s γ → Type ℓ
    All ξ = ∀ {a} {A : S.Ty Γ a} {t : L.Term Γ a} (d : S.Has s A t) →
      PathP (λ i → B.sub-family σ A δ γ q (sval σ t δ γ q i) i)
        (evalW (Z.substituteHas fit d) δ η) (evalW d γ ξ)

    sufficient : {ξ : WEnv s γ} → Pays ξ → All ξ
    sufficient {ξ} paid d = subC {s = s} {u} σ fit d δ η γ ξ q paid

    necessary : {ξ : WEnv s γ} → All ξ → Pays ξ
    necessary all v = all (S.var v)

    slot-computation : {ξ : WEnv s γ} (paid : Pays ξ) →
      Path (Pays ξ) (necessary {ξ} (sufficient {ξ} paid)) paid
    slot-computation paid = refl
