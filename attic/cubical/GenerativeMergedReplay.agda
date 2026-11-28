{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeMergedReplay where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; fiber; invEquiv; equivΠCod; idEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Functions.FunExtEquiv using (funExtEquiv)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-snd; Σ-cong-equiv-fst; Σ-contractFst; Σ-assoc-≃; Σ-assoc-swap-≃; ≃-×)
import PureLambdaSyntax as L
import GenerativeTelescope as S
import GenerativeTelescopeSubstitution as Z
import GenerativeReplayPayments
import GenerativeWarrants

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  open GenerativeWarrants.Model K T Answers using (module B; module D; WEnv)
  open GenerativeReplayPayments.Model K T Answers using (Extension; Due; split; module Replay)

  -- Runs with unrelated source telescopes, substitutions and clock paths
  -- may be offered to the same receiving program at the same erased cut.
  record Run {Γ} (s : S.Tel Γ) (γ : D.Env Γ) : Type ℓ where
    constructor run
    field
      {Δ} : L.Ctx
      u : S.Tel Δ
      σ : L.Sub Γ Δ
      fit : Z.SubFit s u σ
      δ : D.Env Δ
      η : WEnv u δ
      q : B.EnvLine (D.subEnv σ δ) γ

    open Replay {s = s} {u} σ fit δ η γ q public using (Pays; canonical; pinned)
    arrives : WEnv s γ
    arrives = fst (fst canonical)

  -- A section of per-run agreements over J includes compatibility with
  -- the paths of J, including its loops. J may also be empty.
  module Family {k Γ} {s : S.Tel Γ} {γ : D.Env Γ} (J : Type k) (runs : J → Run s γ) where
    Policy = WEnv s γ

    arrivals : J → Policy
    arrivals j = Run.arrives (runs j)

    repeat : Policy → J → Policy
    repeat h _ = h

    Common = Σ[ h ∈ Policy ] ((j : J) → Run.Pays (runs j) h)

    agrees : Common ≃ fiber {B = J → Policy} repeat arrivals
    agrees = Σ-cong-equiv-snd {A = Policy} components
      where
      flip : {x y : Policy} → Path Policy x y ≃ Path Policy y x
      flip = isoToEquiv (iso sym sym (λ _ → refl) (λ _ → refl))
      components : (h : Policy) → ((j : J) → Run.Pays (runs j) h) ≃ Path (J → Policy) (repeat h) arrivals
      components h = equivΠCod {G = λ j → Path Policy h (arrivals j)}
          (λ j → invEquiv (Run.pinned (runs j) h) ∙ₑ flip {arrivals j} {h})
        ∙ₑ funExtEquiv {B = λ _ _ → Policy} {f = repeat h} {g = arrivals}

    -- An additional distinguished run accounts for the candidate common
    -- environment and its own receipt. Each other run must agree with
    -- that particular arrival. The comparisons themselves remain data.
    module With (origin : Run s γ) where
      Bounds : Policy → Type (ℓ-max ℓ k)
      Bounds h = Run.Pays origin h × ((j : J) → Run.Pays (runs j) h)

      Compatible = (j : J) → Path Policy (arrivals j) (Run.arrives origin)

      merge : Σ Policy Bounds ≃ Compatible
      merge = invEquiv (Σ-assoc-≃ {A = Policy} {B = Run.Pays origin}
          {C = λ h _ → (j : J) → Run.Pays (runs j) h})
        ∙ₑ Σ-contractFst {B = λ (z : Σ Policy (Run.Pays origin)) → (j : J) → Run.Pays (runs j) (fst z)}
          (Run.canonical origin)
        ∙ₑ equivΠCod (λ j → invEquiv (Run.pinned (runs j) (Run.arrives origin)))

      -- Fresh binders do not discharge cross-run disagreement. The reply
      -- to a growing, merged frame owes both the remaining declarations
      -- and the comparisons of warrants produced by the independent runs.
      growth : ∀ {Ξ} {v : S.Tel Ξ} {ε : D.Env Ξ} (e : Extension s γ v ε) →
        (Σ[ h ∈ WEnv v ε ] Bounds (fst (fst (split e) h))) ≃ (Compatible × Due e)
      growth {v = v} {ε} e = Σ-cong-equiv-fst {A = WEnv v ε} {A' = Policy × Due e}
          {B = λ (z : Policy × Due e) → Bounds (fst z)} (split e)
        ∙ₑ Σ-assoc-swap-≃ {A = Policy} {B = λ _ → Due e} {B' = Bounds}
        ∙ₑ ≃-× merge (idEquiv (Due e))
