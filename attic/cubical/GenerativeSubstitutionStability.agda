{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSubstitutionStability where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaSyntax as L
import PureLambdaDirected as P
import PureLambdaStructure as St
import GenerativeTelescope as G
import GenerativeReadback as R
import GenerativeTelescopeSubstitution as Z
import GenerativeConversionReindexing
import GenerativeWarrantNormalization
import GenerativeNormalizedForms

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  open GenerativeWarrantNormalization.Model K T Answers using (forward)
  private module Normal = GenerativeNormalizedForms.Model K T Answers using (module Family)

  module Map {Γ Δ} {s : G.Tel Γ} {r : G.Tel Δ} (σ : L.Sub Γ Δ) (fit : Z.SubFit s r σ) where
    open GenerativeConversionReindexing.Model.Map K T Answers {s = s} {r} σ fit public using (module Program)

    -- A portable source may normalize before leaving its capture, or the
    -- receiver may first substitute its actual program and normalize there.
    -- Both executions return equal checked normal code and actual evidence.
    normalize-substitution : ∀ {a} {A : G.Ty Γ a} {t} (V : G.Valid s) (U : G.Valid r) (h : G.Has s A t) →
      Normal.Family.normal U (G.subTy σ A) (Z.substituteHas fit (R.readback V h)) ≡
      Normal.Family.normal U (G.subTy σ A) (Z.substituteHas fit h)
    normalize-substitution {A = A} {t} V U h =
      sym (fst (NF.classify (St.subst-eq σ e) (Z.substituteHas fit h) (Z.substituteHas fit (R.readback V h)))
        (Program.reindex e h (R.readback V h) (forward V (P.normalize t) h)))
      where
      module NF = Normal.Family U (G.subTy σ A)
      e = P.equation (P.normalize t)
