{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSliceWorlds where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEq; invEquiv; secEq; fiber)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; Σ-cong-equiv-snd; fiberProjEquiv)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeAnnotatedScope as C
import GenerativeEmbedding as Emb
import GenerativeCutRealization as Realize
import GenerativeSupportMask as Mask
import GenerativeSupportClosure as Closure
import GenerativeSliceEvidence as Slice

open import GenerativeProjectionLogic using (graph)

-- A raw value on the omitted side need not exist. Keep its proposed
-- reconstruction and the path identifying its visible coordinates.
module Projection {ℓ} {X Y : Type ℓ} (f : X → Y) (Q : Y → Type ℓ) (H : X → Type ℓ) where
  Visible = Σ Y Q
  Missing : Visible → Type ℓ
  Missing (y , _) = Σ[ old ∈ fiber f y ] H (fst old)

  private
    Inputs : (Σ Y (fiber f)) → Type ℓ
    Inputs (y , x , _) = Q y × H x

    order : (Σ (Σ Y (fiber f)) Inputs) ≃ Σ Visible Missing
    order = isoToEquiv (iso (λ { ((y , x , p) , q , h) → (y , q) , (x , p) , h })
      (λ { ((y , q) , (x , p) , h) → (y , x , p) , q , h })
      (λ _ → refl) (λ _ → refl))

  rearrange : (Σ[ x ∈ X ] Q (f x) × H x) ≃ Σ Visible Missing
  rearrange = Σ-cong-equiv-fst {B = Inputs} (graph f) ∙ₑ order

module Model {ℓ} (K Ticket : Type ℓ) (Answers : K → Ticket → Type ℓ) where
  private
    module E = Emb.Model K Ticket Answers using (worlds; module I; module D)
    module S = Slice.Model K Ticket Answers using (visible; Hidden; split)
    module R = Realize.Model K Ticket Answers using (Due; pay)
    module I = E.I using (World; env)
    module D = E.D using (Env; renEnv)

    read : ∀ {Γ} (T : G.Tel Γ) → I.World (E.worlds T) ≃ Σ (D.Env Γ) (R.Due T)
    read T = graph (I.env (E.worlds T)) ∙ₑ Σ-cong-equiv-snd (R.pay T)

  module At {Γ} (s : C.ScopeCode Γ) (m : Mask.Mask Γ) (h : Closure.Closed s m) where
    Full = I.World (E.worlds (C.scope s))
    short = S.visible s m h
    Visible = I.World (E.worlds short)

    keep : D.Env Γ → D.Env (Mask.select m)
    keep = D.renEnv (Mask.include m)

    module P = Projection keep (R.Due short) (S.Hidden s m) using (Missing; rearrange)

    abstract
      arranged : Full ≃ Σ (Σ (D.Env (Mask.select m)) (R.Due short)) P.Missing
      arranged = read (C.scope s) ∙ₑ Σ-cong-equiv-snd (S.split s m h) ∙ₑ P.rearrange

      project : Full → Visible
      project γ = invEq (read short) (fst (fst arranged γ))

      coordinates : (γ : Full) → Path (D.Env (Mask.select m)) (I.env (E.worlds short) (project γ)) (keep (I.env (E.worlds (C.scope s)) γ))
      coordinates γ = cong fst (secEq (read short) (fst (fst arranged γ)))


    -- The caller only has the actual retained world. A repair supplies
    -- all hidden raw slot values together with their evidence in the
    -- reconstructed prefixes, and identifies the full visible environment.
    Repairs : Visible → Type ℓ
    Repairs ξ = Σ[ old ∈ fiber keep (I.env (E.worlds short) ξ) ] S.Hidden s m (fst old)

    abstract
      world-extensions : (ξ : Visible) → fiber project ξ ≃ Repairs ξ
      world-extensions ξ =
        Σ-cong-equiv-snd (λ γ → congEquiv (read short) ∙ₑ
          compPathlEquiv (sym (secEq (read short) (fst (fst arranged γ))))) ∙ₑ
        Σ-cong-equiv-fst {B = λ z → fst z ≡ fst (read short) ξ} arranged ∙ₑ
        invEquiv (fiberProjEquiv _ P.Missing (fst (read short) ξ))

      rehydrate : {ξ : Visible} → Repairs ξ → Full
      rehydrate {ξ} repair = fst (invEq (world-extensions ξ) repair)

      recovers : {ξ : Visible} (repair : Repairs ξ) → project (rehydrate repair) ≡ ξ
      recovers {ξ} repair = snd (invEq (world-extensions ξ) repair)


    -- The projection-specific left/right adjoints quantify over the
    -- actual missing slot values, tracks and warrants computed above.
    module Logic = GenerativeProjectionLogic.Along project Repairs world-extensions
      using (pull; some; every; left-adjoint; right-adjoint; some-map; every-map)
