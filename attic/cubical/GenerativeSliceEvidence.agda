{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSliceEvidence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; idEquiv; invEquiv; fiber)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (≃-×; Σ-cong-equiv-fst; fiberProjEquiv)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import PureLambdaSyntax as L
import GenerativeAnnotation as N
import GenerativeAnnotatedScope as C
import GenerativeAnnotationRenaming as R
import GenerativeTelescope as G
import GenerativeCutRealization as Realize
import GenerativeEmbedding as Emb
import GenerativeSupportMask as Mask
import GenerativeSupportClosure as Closure
import GenerativeSupportTerms as Short
import GenerativeRequestSlice as Slice

private
  assoc : ∀ {ℓ} {X Y Z : Type ℓ} → ((X × Y) × Z) ≃ (X × (Y × Z))
  assoc = isoToEquiv (iso (λ { ((x , y) , z) → x , y , z }) (λ { (x , y , z) → (x , y) , z })
    (λ _ → refl) (λ _ → refl))

  exchange : ∀ {ℓ} {X Y Z : Type ℓ} → ((X × Y) × Z) ≃ ((X × Z) × Y)
  exchange = isoToEquiv (iso swap swap (λ _ → refl) (λ _ → refl))
    where
    swap : ∀ {ℓ} {X Y Z : Type ℓ} → (X × Y) × Z → (X × Z) × Y
    swap ((x , y) , z) = (x , z) , y

  pair-unit : ∀ {ℓ} → Unit* {ℓ} ≃ (Unit* {ℓ} × Unit* {ℓ})
  pair-unit = isoToEquiv (iso (λ _ → tt* , tt*) (λ _ → tt*) (λ _ → refl) (λ _ → refl))

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  private
    module Sem = Emb.Model Key Ticket Answers using (module D; module I; El; ren-family; worlds)
    module Cut = Realize.Model Key Ticket Answers using (Due; pay; module X)
  module D = Sem.D using (Env; renEnv)

  -- Full raw values are fixed here. Each omitted field must be inhabited
  -- for its actual value in its own raw prefix. Retained declarations
  -- can depend on earlier retained values, including entire functions.
  Hidden : ∀ {Γ} → C.ScopeCode Γ → Mask.Mask Γ → D.Env Γ → Type ℓ
  Hidden C.rootC Mask.nil ρ = Unit*
  Hidden (C.snocC s F) (Mask.mark m true) ρ = Hidden s m (Cut.X.tail ρ)
  Hidden (C.snocC s F) (Mask.mark m false) ρ =
    Hidden s m (Cut.X.tail ρ) × Sem.El (N.family F) (Cut.X.tail ρ) (ρ L.vz)

  visible : ∀ {Γ} (s : C.ScopeCode Γ) (m : Mask.Mask Γ) → Closure.Closed s m → G.Tel (Mask.select m)
  visible s m h = C.scope (Slice.Scope.code (Slice.restrict s m h))

  split : ∀ {Γ} (s : C.ScopeCode Γ) (m : Mask.Mask Γ) (h : Closure.Closed s m) (ρ : D.Env Γ) →
    Cut.Due (C.scope s) ρ ≃ (Cut.Due (visible s m h) (D.renEnv (Mask.include m) ρ) × Hidden s m ρ)
  split C.rootC Mask.nil h ρ = pair-unit
  split (C.snocC s F) (Mask.mark m false) h ρ = ≃-× (split s m h (Cut.X.tail ρ)) (idEquiv _) ∙ₑ assoc
  split (C.snocC s F) (Mask.mark m true) (h , uses) ρ = ≃-× (split s m h (Cut.X.tail ρ)) slot ∙ₑ exchange
    where
    r = Short.scopeF m F uses
    k = Mask.include m
    δ = Cut.X.tail ρ
    x = ρ L.vz
    family = cong N.family (sym (snd r)) ∙ R.form k (fst r)
    slot = pathToEquiv (cong (λ A → Sem.El A δ x) family ∙
      Sem.ren-family k (N.family (fst r)) δ (D.renEnv k δ) (λ _ → refl) x)

  module At {Γ} (s : C.ScopeCode Γ) (m : Mask.Mask Γ) (h : Closure.Closed s m) (ρ : D.Env Γ) where
    Full = fiber {B = D.Env Γ} (Sem.I.env (Sem.worlds (C.scope s))) ρ
    Small = Cut.Due (visible s m h) (D.renEnv (Mask.include m) ρ)
    HiddenEvidence = Hidden s m ρ

    -- This equivalence includes the archived full world's path to ρ.
    layout : Full ≃ (Small × HiddenEvidence)
    layout = Cut.pay (C.scope s) ρ ∙ₑ split s m h ρ

    project : Full → Small
    project f = fst (fst layout f)

    -- Fix the exact evidence already present at the visible cut. A
    -- rehydration supplies exactly the omitted witnesses, with all paths.
    residual : (paid : Small) → fiber project paid ≃ HiddenEvidence
    residual paid = Σ-cong-equiv-fst {B = λ p → fst p ≡ paid} layout ∙ₑ
      invEquiv (fiberProjEquiv _ (λ _ → HiddenEvidence) paid)
