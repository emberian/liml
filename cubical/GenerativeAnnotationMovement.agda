{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeAnnotationMovement where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Unit.Base using (tt)
open import Cubical.Data.Sigma.Base using (_×_)
import PureLambdaSyntax as L
import PureLambdaStructure as S
open import GenerativeTelescope
import GenerativeTelescopeActions as E
open import GenerativeAnnotation
import GenerativeAnnotationTraversal as Tr
import GenerativeAnnotationAction as Act
import GenerativeAnnotatedMap as Map

private variable
  Γ Δ : L.Ctx
  a b : L.Ty

private
  infixr 18 _∙c_
  _∙c_ = E.eq-trans

  -- Expressing renaming as a substitution preserves the whole family,
  -- even when its key is a reducible program in an earlier scope.
  as-renaming : (r : L.Ren Γ Δ) (A : Ty Γ a) → subTy (Tr.asSub r) A ≡ renTy r A
  as-renaming r A = sym (E.sub-ren r L.idS A) ∙ E.sub-id (renTy r A)

  under-entry : (σ : L.Sub Γ Δ) (τ : L.Sub (Γ L.▻ b) (Δ L.▻ b))
    (var-agrees : S.SubEq τ (L.liftS σ)) {A : Ty Γ a} {C : Ty Δ a} →
    C ≅ subTy σ A → wkTy C ≅ subTy τ (wkTy A)
  under-entry σ τ law {A} eq = E.ren-eq L.wk eq ∙c
    E.eq-path (sym (E.sub-wk σ A) ∙ sym (E.sub-ext law (wkTy A)))

module Rename = Act.Action (λ Γ Δ → L.Ren Γ Δ) (λ r v → varC (r v)) L.liftR Tr.asSub
  (λ _ _ → refl) Tr.rename-binder

private
  ren-lift : (r : L.Ren Γ Δ) (T : Tel Γ) (U : Tel Δ) {A : Ty Γ a} {B : Ty Δ a} →
    Rename.Fit r T U → B ≅ subTy (Tr.asSub r) A →
    Rename.Fit (L.liftR r) (snoc T A) (snoc U B)
  ren-lift r T U h e L.vz = tt , under-entry (Tr.asSub r) (Tr.asSub (L.liftR r)) (Tr.rename-binder r) e
  ren-lift r T U h e (L.vs v) = tt ,
    under-entry (Tr.asSub r) (Tr.asSub (L.liftR r)) (Tr.rename-binder r) (snd (h v))

module Renaming = Rename.Sound (λ r T U h e → ren-lift r T U h e)

private
  weak : (T : Tel Γ) (B : Ty Γ b) → Rename.Fit L.wk T (snoc T B)
  weak T B v = tt , E.eq-path (sym (as-renaming L.wk (lookup T v)))

  weaken : (T : Tel Γ) (B : Ty Γ b) (c : ExprCode Γ a) → Okay T c →
    Okay (snoc T B) (Tr.Ren.expr L.wk c) × (inferred (snoc T B) (Tr.Ren.expr L.wk c) ≅ wkTy (inferred T c))
  weaken T B c p = fst w , snd w ∙c E.eq-path (as-renaming L.wk (inferred T c))
    where w = Renaming.expr L.wk T (snoc T B) (weak T B) c p

module Substitution = Act.Action Tr.Sub (λ σ v → σ v) Tr.lift (λ σ v → Tr.erase σ v)
  (λ _ _ → refl) Tr.lift-erases

lift-fit : (σ : Tr.Sub Γ Δ) (T : Tel Γ) (U : Tel Δ) {A : Ty Γ a} {B : Ty Δ a} →
  Substitution.Fit σ T U → B ≅ subTy (Tr.erase σ) A →
  Substitution.Fit (Tr.lift σ) (snoc T A) (snoc U B)
lift-fit σ T U h e L.vz = tt , under-entry (Tr.erase σ) (Tr.erase (Tr.lift σ)) (Tr.lift-erases σ) e
lift-fit σ T U {B = B} h e (L.vs v) = fst w ,
  snd w ∙c under-entry (Tr.erase σ) (Tr.erase (Tr.lift σ)) (Tr.lift-erases σ) (snd (h v))
  where w = weaken U B (σ v) (fst (h v))

module Move = Substitution.Sound (λ σ T U h e → lift-fit σ T U h e)

-- Project the finite transmitted map to a slot action. The newest
-- supplied program was admitted at the type computed by its prefix.
slots : Map.Args Δ Γ → Tr.Sub Γ Δ
slots Map.noArgs ()
slots (Map.entry m e) L.vz = e
slots (Map.entry m e) (L.vs v) = slots m v

slots-erase : (m : Map.Args Δ Γ) → S.SubEq (Tr.erase (slots m)) (Map.terms m)
slots-erase Map.noArgs ()
slots-erase (Map.entry m e) L.vz = refl
slots-erase (Map.entry m e) (L.vs v) = slots-erase m v

private
  paid-lookup : (T : Tel Γ) (U : Tel Δ) (m : Map.Args Δ Γ) → Map.Paid T U m →
    (v : L.Var Γ a) → Okay U (slots m v) × (inferred U (slots m v) ≅ subTy (Map.terms m) (lookup T v))
  paid-lookup root U Map.noArgs _ ()
  paid-lookup (snoc T A) U (Map.entry m e) (p , q , r) L.vz =
    q , r ∙c E.eq-path (sym (E.sub-ren L.wk (Map.terms (Map.entry m e)) A))
  paid-lookup (snoc T A) U (Map.entry m e) (p , q , r) (L.vs v) =
    fst w , snd w ∙c E.eq-path (sym (E.sub-ren L.wk (Map.terms (Map.entry m e)) (lookup T v)))
    where w = paid-lookup T U m p v

paid-fit : (T : Tel Γ) (U : Tel Δ) (m : Map.Args Δ Γ) → Map.Paid T U m → Substitution.Fit (slots m) T U
paid-fit T U m p v = fst w , snd w ∙c E.eq-path (sym (E.sub-ext (slots-erase m) (lookup T v)))
  where w = paid-lookup T U m p v
