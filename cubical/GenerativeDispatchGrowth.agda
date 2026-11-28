{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeDispatchGrowth where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; fiber; invEq; retEq; secEq)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.HLevels using (isOfHLevelPathP')
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-snd; Σ-cong-equiv-fst)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeCutRealization
import GenerativeEmbedding
import DependentInterface
import PureLambdaDenotation
import ExternalCutRealization
import FiberGrowth

private
  abstract
    compare-fibers : ∀ {a b c d} {A : Type a} {B : Type b} {C : Type c} {D : Type d}
      (e : A ≃ C) (h : B ≃ D) (f : C → D) (y : B) →
      fiber (λ x → invEq h (f (fst e x))) y ≃ fiber f (fst h y)
    compare-fibers e h f y = Σ-cong-equiv-snd (λ x → congEquiv h ∙ₑ
        compPathlEquiv (sym (secEq h (f (fst e x))))) ∙ₑ
      Σ-cong-equiv-fst {B = λ z → f z ≡ fst h y} e

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private
    module C = GenerativeCutRealization.Model K T Answers using (Due; exact)
    module B = GenerativeEmbedding.Model K T Answers using (worlds)
    module X = ExternalCutRealization.Model K T using (Tracked)
    module I = DependentInterface.Model K T using (Context; context)
    module D = PureLambdaDenotation.Model K T using (Env; subEnv)

  -- σ is the actual written program for each slot of the saved telescope.
  -- ρ interprets receiving variables on both charts and along their seams.
  module Chart {Γ Δ} (s : G.Tel Γ) (σ : L.Sub Γ Δ)
    {Old New Boundary : Type ℓ} (l : Boundary → Old) (r : Boundary → New)
    (ρ : Pushout l r → D.Env Δ) where

    Before After : I.Context Δ
    Before = I.context {Γ = Δ} Old (λ x v → ρ (inl x) v)
    After = I.context {Γ = Δ} (Pushout l r) (λ z v → ρ z v)
    OldMap NewMap : Type ℓ
    OldMap = X.Tracked {Γ} {Δ} (B.worlds s) Before σ
    NewMap = X.Tracked {Γ} {Δ} (B.worlds s) After σ

    -- Each slot's type is evaluated in its actual predecessor's environment.
    -- This also covers dependent functions and receipts with higher paths.
    Due : Pushout l r → Type ℓ
    Due z = C.Due s (D.subEnv σ (ρ z))

    module W = FiberGrowth.Growth l r Due using (Section; Saved; Residual; restrict; extend; growth-obligations)

    abstract
      before : OldMap ≃ W.Saved
      before = C.exact s Before σ

      after : NewMap ≃ W.Section
      after = C.exact s After σ

    restrict : NewMap → OldMap
    restrict m = invEq before (W.restrict (fst after m))

    -- The old world map, its proof of following the written substitution,
    -- and the equality to this saved map are all included in this fiber.
    -- Two charts may share multiple old cases or identify them at a seam.
    surviving-maps : (saved : OldMap) → fiber restrict saved ≃ W.Residual (fst before saved)
    surviving-maps saved = compare-fibers after before W.restrict saved
      ∙ₑ W.growth-obligations (fst before saved)

    module Restore (saved : OldMap) (repair : W.Residual (fst before saved)) where
      receipts = W.extend (fst before saved) repair
      reopened : NewMap
      reopened = invEq after receipts

      resumes : restrict reopened ≡ saved
      resumes = cong (λ f → invEq before (W.restrict f)) (secEq after receipts) ∙ retEq before saved

      observes : (z : Pushout l r) → fst after reopened z ≡ receipts z
      observes z i = secEq after receipts i z

      -- A predicate may inspect the supplied evidence itself. Holding this
      -- regraft fixed, its fresh cases must agree along precisely its chosen
      -- receipt path. The endpoint proof can distinguish different regrafts.
      module Predicate {e} (P : (z : Pushout l r) → Due z → Type e)
        (old : (x : Old) → P (inl x) (fst before saved x)) where
        module A = FiberGrowth.Growth l r (λ z → P z (receipts z)) using (restrict; growth-obligations; extend)

        Residual = Σ[ fresh ∈ ((y : New) → P (inr y) (fst repair y)) ]
          ((b : Boundary) → PathP (λ i → P (push b i) (snd repair b i))
            (old (l b)) (fresh (r b)))

        survives : fiber A.restrict old ≃ Residual
        survives = A.growth-obligations old

        -- For a mere predicate the seam contributes no further choice.
        -- Proof irrelevance only has to hold at the fresh seam endpoints.
        -- The cases themselves, their receipts, and P elsewhere may be higher.
        module AtPropositions (mere : (b : Boundary) → isProp (P (inr (r b)) (fst repair (r b)))) where
          Fresh = (y : New) → P (inr y) (fst repair y)

          private
            seams : (fresh : Fresh) (b : Boundary) →
              isContr (PathP (λ i → P (push b i) (snd repair b i)) (old (l b)) (fresh (r b)))
            seams fresh b = isOfHLevelPathP' {A = λ i → P (push b i) (snd repair b i)} 0
              (mere b) (old (l b)) (fresh (r b))

          fresh-only : fiber A.restrict old ≃ Fresh
          fresh-only = survives ∙ₑ isoToEquiv (iso fst
            (λ fresh → fresh , (λ b → fst (seams fresh b))) (λ _ → refl)
            (λ { (fresh , h) i → fresh , λ b → snd (seams fresh b) (h b) i }))

        -- Pay the new cases and seam, then run the predicate at the concrete
        -- receipts observed while reopening the archived substitution.
        run : Residual → (z : Pushout l r) → P z (fst after reopened z)
        run d z = subst (P z) (sym (observes z)) (A.extend old d z)
