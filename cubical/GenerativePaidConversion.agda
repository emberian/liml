{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativePaidConversion where

open import Cubical.Foundations.Prelude
import PureLambdaDirected as P
import GenerativeTelescope as G
import GenerativePaidComparison
import GenerativePaidAlignment
import GenerativeWarrantNormalization

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module Input = GenerativePaidComparison.Model K T Answers using (module W; module D)
  private module Align = GenerativePaidAlignment.Model K T Answers using (Readback; from-readback; fixed)
  private module Law = GenerativeWarrantNormalization.Model K T Answers using (forward)
  open GenerativePaidComparison.Model K T Answers public using (Comparison)

  abstract
    -- The programs can have different source syntax, different typing
    -- derivations and different paid telescopes. The stated moves of
    -- the family, erased value and installed slot evidence determine
    -- the exact line over which the actual result witness travels.
    agreement : Comparison
    agreement = Align.from-readback readback
      where
      readback : Align.Readback
      readback {t = t} V h = Law.forward V (P.normalize t) h

    fixed : ∀ {Γ a} {s : G.Tel Γ} {A : G.Ty Γ a} {t}
      (V : G.Valid s) (h k : G.Has s A t) (ρ : Input.D.Env Γ) (η : Input.W.WEnv s ρ) →
      Input.W.evalW h ρ η ≡ Input.W.evalW k ρ η
    fixed = Align.fixed agreement

