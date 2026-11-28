{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeMonicRegraft where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using ([]; _∷_)
import PureLambdaSyntax as L
import PureLambdaStructure as S
open import GenerativeAnnotation
import GenerativeAnnotationTraversal as Tr
import GenerativeAnnotationLaws as Law
import GenerativeAnnotationMovement as Move
import GenerativeAnnotationMonicity as Test
open import GenerativeRenamingReflection using (Injective; lift-injective; reflect-term)

private variable
  Γ Δ Θ : L.Ctx
  a : L.Ty

module R = Test.For (λ Γ Δ → L.Ren Γ Δ) (λ r v → varC (r v)) L.liftR Tr.asSub
  (λ _ _ → refl) Tr.rename-binder
module Renaming = R.Paid (λ m T U h e → Move.ren-lift m T U h e)

module Sub = Test.For Tr.Sub (λ σ v → σ v) Tr.lift (λ σ v → Tr.erase σ v)
  (λ _ _ → refl) Tr.lift-erases
module Relocate = Sub.Paid (λ m T U h e → Move.lift-fit m T U h e)

private
  ren-as-sub : (r : L.Ren Γ Δ) (t : L.Term Γ a) → L.substT (Tr.asSub r) t ≡ L.rename r t
  ren-as-sub r t = sym (S.subst-rename r L.idS t) ∙ S.subst-id (L.rename r t)

ren-monic : (r : L.Ren Γ Δ) → Injective r → R.Monic r
ren-monic r h [] s t e = reflect-term r h {s} {t}
  (L.eq-trans (S.eq-path (sym (ren-as-sub r s))) (L.eq-trans e (S.eq-path (ren-as-sub r t))))
ren-monic r h (a ∷ as) = ren-monic (L.liftR r) (lift-injective r h) as

-- An authored slot program may compute a handle through redexes at any
-- arity. Its future binder extensions preserve this beta-eta comparison.
Agrees : Tr.Sub Γ Δ → L.Ren Γ Δ → Type
Agrees {Γ} σ r = ∀ {a} (v : L.Var Γ a) → term (σ v) L.≈ L.var (r v)

private
  lift-agrees : (σ : Tr.Sub Γ Δ) (r : L.Ren Γ Δ) → Agrees σ r →
    Agrees (Tr.lift {a = a} σ) (L.liftR r)
  lift-agrees σ r e L.vz = L.eq-refl
  lift-agrees σ r e (L.vs v) = L.eq-trans (S.eq-path (Tr.rename-erases L.wk (σ v))) (S.rename-eq L.wk (e v))

computes-renaming : (σ : Tr.Sub Γ Δ) (r : L.Ren Γ Δ) → Agrees σ r → Injective r → Sub.Monic σ
computes-renaming σ r agrees inj [] s t e = reflect-term r inj {s} {t}
  (L.eq-trans (L.eq-sym (commutes s)) (L.eq-trans e (commutes t)))
  where
  commutes : ∀ {a} (x : L.Term _ a) → L.substT (Tr.erase σ) x L.≈ L.rename r x
  commutes x = L.eq-trans (S.pointwise-subst {θ = Tr.erase σ} {τ = Tr.asSub r} agrees x) (S.eq-path (ren-as-sub r x))
computes-renaming σ r agrees inj (a ∷ as) =
  computes-renaming (Tr.lift σ) (L.liftR r) (lift-agrees σ r agrees) (lift-injective r inj) as

private
  many : (as : _) (σ : Tr.Sub Γ Δ) (τ : Tr.Sub Δ Θ) (υ : Tr.Sub Γ Θ) →
    Law.SubSub.Rel σ τ υ → Law.SubSub.Rel (Sub.lifts as σ) (Sub.lifts as τ) (Sub.lifts as υ)
  many [] σ τ υ h = h
  many (a ∷ as) σ τ υ h = many as (Tr.lift σ) (Tr.lift τ) (Tr.lift υ)
    (Law.SubSub.under {σ = σ} {τ} {υ} h)

  staged : (σ : Tr.Sub Γ Δ) (τ : Tr.Sub Δ Θ) (υ : Tr.Sub Γ Θ) → Law.SubSub.Rel σ τ υ → (t : L.Term Γ a) →
    L.substT (Tr.erase τ) (L.substT (Tr.erase σ) t) ≡ L.substT (Tr.erase υ) t
  staged σ τ υ h t = S.subst-comp (Tr.erase σ) (Tr.erase τ) t ∙
    S.subst-cong (λ v → sym (Tr.Erases.expr-erases τ (σ v)) ∙ cong term (h v)) t

-- One can compose certified program substitutions without searching for
-- an inverse, even if neither map supplies an inhabitant for a fresh slot.
compose : (σ : Tr.Sub Γ Δ) (τ : Tr.Sub Δ Θ) → Sub.Monic σ → Sub.Monic τ → Sub.Monic (Law.then σ τ)
compose σ τ h k as s t e = h as s t (k as _ _ (L.eq-trans (S.eq-path (leg s)) (L.eq-trans e (S.eq-path (sym (leg t))))))
  where
  leg = staged (Sub.lifts as σ) (Sub.lifts as τ) (Sub.lifts as (Law.then σ τ))
    (many as σ τ (Law.then σ τ) (λ _ → refl))
