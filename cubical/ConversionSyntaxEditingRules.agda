{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxEditingRules where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; idEquiv; invEquiv; isEquiv; equivΠCod; fiber)
open import Cubical.Foundations.Equiv.Fiberwise as Family using ()
open import Cubical.Foundations.Univalence using (EquivJ)
import Cubical.Functions.Fibration as Bundle
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; fiberProjEquiv; curryEquiv)
open import ConversionSyntaxEditing using (Script)
import ConversionSyntaxEditing

private
  precompose : ∀ {i j} {A B : Type i} (P : B → Type j) (e : A ≃ B) →
    ((b : B) → P b) ≃ ((a : A) → P (fst e a))
  precompose P e = (λ f a → f (fst e a)) ,
    EquivJ (λ A e → isEquiv (λ (f : (b : _) → P b) (a : A) → f (fst e a)))
      (snd (idEquiv _)) e

-- A compiler from inspected documents and their residuals is globally
-- invertible. If reading its result returns the submitted document, the
-- compiler at that document also classifies every source yielding it.
module Exact {i j k} {D : Type i} (Residual : D → Type j) {Source : Type k}
       (emit : Σ D Residual ≃ Source) (inspect : Source → D)
       (reads : (p : Σ D Residual) → inspect (fst emit p) ≡ fst p) where
  build : (d : D) → Residual d → fiber inspect d
  build d u = fst emit (d , u) , reads (d , u)

  exact : (d : D) → isEquiv (build d)
  exact = Family.fiberEquiv Residual (fiber inspect) build
    (subst isEquiv (funExt moved) (snd bundle))
    where
    bundle = emit ∙ₑ Bundle.totalEquiv inspect
    moved : (p : Σ D Residual) → fst bundle p ≡ (fst p , build (fst p) (snd p))
    moved p i = reads p i , fst emit p , λ j → reads p (i ∧ j)

module At {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  module E = ConversionSyntaxEditing.At X F gate
  open E
  open M using (Con; Body)

  view : ∀ {G} {Γ : Con G} {x A} (s : Script) → Body Γ x A → Doc Γ x A s
  view s b = fst (cut s b)

  -- Objects in the left fiber are actual authored source bodies together
  -- with a path to the submitted document, including paths in request data.
  sources : ∀ {G} {Γ : Con G} {x A} (s : Script) (d : Doc Γ x A s) →
    fiber (view s) d ≃ Fill d
  sources {Γ = Γ} {x} {A} s d =
    Σ-cong-equiv-fst {B = λ p → fst p ≡ d} (decompose s)
    ∙ₑ invEquiv (fiberProjEquiv (Doc Γ x A s) Fill d)

  rebuild : ∀ {G} {Γ : Con G} {x A s} (d : Doc Γ x A s) →
    Fill d → fiber (view s) d
  rebuild d u = reclose d u , cong fst (cut-reclose d u)

  -- Track the path witnessing the edited document. Contracting it in the
  -- total space identifies this very implementation as a fiberwise equivalence.
  rebuild-equiv : ∀ {G} {Γ : Con G} {x A s} (d : Doc Γ x A s) → isEquiv (rebuild d)
  rebuild-equiv {Γ = Γ} {x} {A} {s} = Exact.exact Fill
    (invEquiv (decompose {Γ = Γ} {x} {A} s)) (view s) (λ { (d , u) → cong fst (cut-reclose d u) })

  -- The target may use a different telescope, cut, answer type and script.
  -- Its prescribed edit on visible syntax can both invent and remove holes.
  module Rules {G H : Type ℓ} {Γ : Con G} {Δ : Con H} {x y A B}
      (s t : Script) (revise : Doc Γ x A s → Doc Δ y B t) where
    Editor = (b : Body Γ x A) → fiber (view t) (revise (view s b))
    ResidualRule = (d : Doc Γ x A s) → Fill d → Fill (revise d)

    -- This implementation builds the target body from the edited document
    -- and the rule's residuals. Rereading it recovers the prescribed edit.
    enact : ResidualRule → Editor
    enact rule b = rebuild (revise d) v
      where
      d = view s b
      v = rule d (snd (cut s b))

    enact-equiv : isEquiv enact
    enact-equiv = snd (invEquiv curryEquiv ∙ₑ
      precompose (λ p → Fill (revise (fst p))) (decompose s) ∙ₑ
      equivΠCod (λ b → rebuild (revise (view s b)) , rebuild-equiv (revise (view s b))))

    all-editors : Editor ≃ ResidualRule
    all-editors = invEquiv (enact , enact-equiv)
