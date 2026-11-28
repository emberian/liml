{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSplitRegraft where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using ([]; _∷_)
import PureLambdaSyntax as L
import PureLambdaStructure as S
import GenerativeAnnotationTraversal as Tr
import GenerativeMonicRegraft as Mono

private variable
  Γ Δ : L.Ctx
  a : L.Ty

-- The decoder is arity syntax. No receiving authority or inverse
-- continuation is demanded: conversion reflection uses only its beta-eta law.
Returns : Tr.Sub Γ Δ → L.Sub Δ Γ → Type
Returns {Γ} σ ρ = ∀ {a} (v : L.Var Γ a) → L.substT ρ (Tr.erase σ v) L.≈ L.var v

private
  under : (σ : Tr.Sub Γ Δ) (ρ : L.Sub Δ Γ) → Returns σ ρ → Returns (Tr.lift {a = a} σ) (L.liftS ρ)
  under σ ρ p L.vz = L.eq-refl
  under σ ρ p (L.vs v) = L.eq-trans (S.eq-path
    (cong (L.substT (L.liftS ρ)) (Tr.lift-erases σ (L.vs v)) ∙ S.lift-sub-comp (Tr.erase σ) ρ (L.vs v)))
    (S.rename-eq L.wk (p v))

  restore : (σ : Tr.Sub Γ Δ) (ρ : L.Sub Δ Γ) → Returns σ ρ → (t : L.Term Γ a) →
    L.substT ρ (L.substT (Tr.erase σ) t) L.≈ t
  restore σ ρ p t = L.eq-trans (S.eq-path (S.subst-comp (Tr.erase σ) ρ t))
    (L.eq-trans (S.pointwise-subst {θ = λ v → L.substT ρ (Tr.erase σ v)} {τ = L.idS} p t) (S.eq-path (S.subst-id t)))

monic : (σ : Tr.Sub Γ Δ) (ρ : L.Sub Δ Γ) → Returns σ ρ → Mono.Sub.Monic σ
monic σ ρ h [] s t eq = L.eq-trans (L.eq-sym (restore σ ρ h s))
  (L.eq-trans (S.subst-eq ρ eq) (restore σ ρ h t))
monic σ ρ h (a ∷ as) = monic (Tr.lift σ) (L.liftS ρ) (under σ ρ h) as
