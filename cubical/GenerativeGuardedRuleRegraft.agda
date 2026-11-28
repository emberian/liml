{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGuardedRuleRegraft where

open import Cubical.Foundations.Prelude
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as Fit
import GenerativeObservationSource as S
import GenerativeObservationTransport as Transport
import GenerativeGuardedFamily as Source
import GenerativeGuardedFamilyModel as Paid
import GenerativeGuardedRuleComposition as Compose

module Model {ℓ} (sig : Source.Signature) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module M = Paid.Model sig K T Answers using (module F; module Base; module D; module W; read-at)
  private module F = M.F using (Method)
  private module Move = Transport.Model F.Method K T Answers using (module Binder; module At)

  module Regraft {Γ Δ} {s : G.Tel Γ} {t : G.Tel Δ} (σ : L.Sub Γ Δ) (fit : Fit.SubFit s t σ)
      (δ : M.D.Env Δ) (ν : M.W.WEnv t δ) (γ : M.D.Env Γ) (η : M.W.WEnv s γ)
      (track : M.W.B.EnvLine (M.D.subEnv σ δ) γ)
      (paid : Move.Binder.sub-paid {s = s} {u = t} σ fit {δ} ν {γ} η track) where
    -- The installed execution at the receiving cut uses the rule already
    -- regrafted by the typed substitution, including both rewrite endpoint
    -- casts. The source execution independently installs its own rule.
    module Rule = Compose.Action sig (S.Substitution.operand {s = s} {u = t} σ fit)
      (M.read-at δ ν) (M.read-at γ η) (Move.At.operand {s = s} {t = t} σ fit δ ν γ η track paid)
      using (compose; module Installed)


    module Installed {left right : M.Base.Registry} (tables : left ≡ right) =
      Rule.Installed K tables using (execute)
