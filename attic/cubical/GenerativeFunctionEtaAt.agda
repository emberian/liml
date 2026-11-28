{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeFunctionEtaAt where
open import Cubical.Foundations.Prelude
import PureLambdaNormal as L
import GenerativeTelescope as G
import GenerativeSemanticEta
import GenerativeWarrantRenaming
import GenerativeWarrants

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  open GenerativeSemanticEta.Model K T Answers using (function-eta-from-weakening)
  open GenerativeWarrantRenaming.Model K T Answers using (weakenW)
  private module W = GenerativeWarrants.Model K T Answers using (WEnv; module D)
  module At {Γ a b} {s : G.Tel Γ} {A : G.Ty Γ a} {F : G.Ty (Γ L.▻ a) b} {f : L.Term Γ (a L.⇒ b)}
    (V : G.Valid s) (d : G.Has s (G.pi A F) f) (ρ : W.D.Env Γ) (η : W.WEnv s ρ) where

    -- Keep the checked weakening and its consumer at this same telescope.
    weak = weakenW {Δ = Γ} {a = a} {b = a L.⇒ b} {u = s} {A = A} {C = G.pi A F} {t = f} d ρ η
    principal = function-eta-from-weakening {Γ} {a} {b} {s} {A} {F} {f} V d ρ η
    eta = principal weak
