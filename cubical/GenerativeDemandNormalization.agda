{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeDemandNormalization where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true)
import PureLambdaNormal as L
import PureLambdaDirected as P
import GenerativeTelescope as G
import GenerativeReadback as R
import GenerativeWarrants
import GenerativeWarrantSupport as S
import GenerativeCulledReplay
import GenerativeWarrantNormalization

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  open GenerativeWarrants.Model K T Answers using (module B; module D; WEnv; evalW)
  open S.Model K T Answers using (Sparse)
  open GenerativeWarrantNormalization.Model K T Answers using (forward)
  private module Replay = GenerativeCulledReplay.Model K T Answers using (module At)

  module At {Γ a} {s : G.Tel Γ} {A : G.Ty Γ a} {t : L.Term Γ a} (V : G.Valid s) (h : G.Has s A t) where
    private module Result = Replay.At (P.equation (P.normalize t)) h (R.readback V h)
    open Result public using (restored)

    -- Reconstruct a source result from the warrants demanded by its
    -- normal program. Every fully paid source run with those warrants
    -- yields precisely this result, even in a higher answer family.
    faithful : (ρ : D.Env Γ) (η : Sparse s (L.embed (L.nf t)) ρ) (full : WEnv s ρ) →
      (∀ {b} (v : L.Var Γ b) (live : S.uses (L.embed (L.nf t)) v ≡ true) → η v live ≡ full v) →
      restored ρ η ≡ evalW h ρ full
    faithful = Result.faithful (forward V (P.normalize t) h)

    independent : (ρ : D.Env Γ) (η ξ : WEnv s ρ) →
      (∀ {b} (v : L.Var Γ b) → S.uses (L.embed (L.nf t)) v ≡ true → η v ≡ ξ v) →
      evalW h ρ η ≡ evalW h ρ ξ
    independent = Result.independent (forward V (P.normalize t) h)
