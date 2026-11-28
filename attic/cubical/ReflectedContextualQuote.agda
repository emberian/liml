{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedContextualQuote where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Foundations.Univalence using (pathToEquiv)
import ReflectedCalculus

module For {ℓ : Level} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module S = ReflectedCalculus.Syntax Atom Edge

  -- Capture and reopen in the lexical telescope. The identity substitution
  -- is a constructor, so reopening really does need the type-identity path.
  Code : {Γ : S.Con} → S.Ty Γ → Type ℓ
  Code {Γ} a = S.Tm Γ (S.codeT Γ a)

  emit : ∀ {Γ a} → S.Tm Γ a → Code a
  emit {Γ} t = S.box Γ t

  reopen : ∀ {Γ a} → Code a → S.Tm Γ a
  reopen {Γ} {a} c = subst (S.Tm Γ) (S.ty-id a) (S.splice c S.ident)

  reopen-emit : ∀ {Γ a} (t : S.Tm Γ a) → reopen (emit t) ≡ t
  reopen-emit {Γ} {a} t =
    cong (subst (S.Tm Γ) (S.ty-id a)) (S.beta-splice t S.ident)
    ∙ fromPathP (S.tm-id t)

  requote : ∀ {Γ a} → Code {Γ} a → Code a
  requote c = emit (reopen c)

  requote-idempotent : ∀ {Γ a} (c : Code {Γ} a) → requote (requote c) ≡ requote c
  requote-idempotent c = cong emit (reopen-emit (reopen c))

  -- Rebuild code at a *changed capture*. No equality between a pulled
  -- ambient code type and a code type in the new host is used here.
  rebase : ∀ {Γ Δ a} → Code a → (σ : S.Sub Δ Γ) → Code (S.pull a σ)
  rebase c σ = emit (S.inst (reopen c) σ)

  rebase-emitted : ∀ {Γ Δ a} (t : S.Tm Γ a) (σ : S.Sub Δ Γ) →
                   rebase (emit t) σ ≡ emit (S.splice (S.box Γ t) σ)
  rebase-emitted t σ = cong emit
    (cong (λ u → S.inst u σ) (reopen-emit t) ∙ sym (S.beta-splice t σ))

  rebase-id : ∀ {Γ a} (c : Code {Γ} a) →
              PathP (λ i → Code (S.ty-id a i)) (rebase c S.ident) (requote c)
  rebase-id c i = emit (S.tm-id (reopen c) i)

  rebase-comp : ∀ {Γ Δ Θ a} (c : Code a) (σ : S.Sub Δ Γ) (τ : S.Sub Θ Δ) →
                PathP (λ i → Code (S.ty-comp a σ τ i))
                      (rebase (rebase c σ) τ) (rebase c (S.comp σ τ))
  rebase-comp c σ τ i = emit (bodies i)
    where
    t = reopen c
    bodies = cong (λ v → S.inst v τ) (reopen-emit (S.inst t σ)) ◁ S.tm-comp t σ τ

  -- Arbitrary finite, nonempty sequences of edits. The source and target
  -- telescopes may themselves depend on earlier replies. Images carry
  -- their body type, which changes along type-composition paths.
  Image : S.Con → Type ℓ
  Image Γ = Σ[ a ∈ S.Ty Γ ] Code a

  advance : ∀ {Γ Δ} → Image Γ → S.Sub Δ Γ → Image Δ
  advance (a , c) σ = S.pull a σ , rebase c σ

  data Itinerary (Γ : S.Con) : S.Con → Type ℓ where
    first : ∀ {Δ} → S.Sub Δ Γ → Itinerary Γ Δ
    then-cut : ∀ {Δ Θ} → Itinerary Γ Δ → S.Sub Θ Δ → Itinerary Γ Θ

  composite : ∀ {Γ Δ} → Itinerary Γ Δ → S.Sub Δ Γ
  composite (first σ) = σ
  composite (then-cut h τ) = S.comp (composite h) τ

  staged : ∀ {Γ Δ} → Image Γ → Itinerary Γ Δ → Image Δ
  staged z (first σ) = advance z σ
  staged z (then-cut h τ) = advance (staged z h) τ

  fuse : ∀ {Γ Δ} (z : Image Γ) (h : Itinerary Γ Δ) →
         staged z h ≡ advance z (composite h)
  fuse z (first σ) = refl
  fuse z@(a , c) (then-cut h τ) =
    cong (λ v → advance v τ) (fuse z h)
    ∙ (λ i → S.ty-comp a (composite h) τ i , rebase-comp c (composite h) τ i)

  -- A dependent client retains a line of evidence over the actual
  -- reconstructed image. This also applies to clients returning higher data.
  fuse-evidence : ∀ {m} {Γ Δ} (P : Image Δ → Type m)
                  (z : Image Γ) (h : Itinerary Γ Δ) (e : P (staged z h)) →
                  PathP (λ i → P (fuse z h i)) e (subst P (fuse z h) e)
  fuse-evidence P z h e = subst-filler P (fuse z h) e

  module Meaning {m : Level} (X : Type m) (F : X → Type m) (gate : X → X → X)
    (atom : Atom → X) (edge : ∀ a b → Edge a b → atom a ≡ atom b) where
    module M = S.Model X F gate atom edge

    run : ∀ {Γ a} → Code a → M.Env Γ → (δ : M.Env Γ) → M.El a δ
    run c γ δ = M.Base.resume (M.val c γ) δ

    -- An open code computation has two environments. A splice at identity
    -- supplies the same environment to both; capturing the result freezes
    -- this choice. This calculation is pointwise in every standard model.
    reopen-value : ∀ {Γ a} (c : Code {Γ} a) (γ : M.Env Γ) →
                   M.val (reopen c) γ ≡ run c γ γ
    reopen-value {Γ} {a} c γ i = M.val
      (subst-filler (S.Tm Γ) (S.ty-id a) (S.splice c S.ident) (~ i)) γ

    rebase-value : ∀ {Γ Δ a} (c : Code {Γ} a) (σ : S.Sub Δ Γ) (host arg : M.Env Δ) →
                   run (rebase c σ) host arg ≡ run c (M.env σ arg) (M.env σ arg)
    rebase-value c σ host arg = reopen-value c (M.env σ arg)

    -- A client may expect to supply its host and argument independently
    -- after a rebase. The exact condition is only imposed on environments
    -- reachable through σ, including an uninhabited environment space.
    IndependentOn : ∀ {Γ Δ a} → Code {Γ} a → S.Sub Δ Γ → Type m
    IndependentOn c σ = ∀ host arg →
      run c (M.env σ arg) (M.env σ arg) ≡ run c (M.env σ host) (M.env σ arg)

    PreservesRun : ∀ {Γ Δ a} → Code {Γ} a → S.Sub Δ Γ → Type m
    PreservesRun c σ = ∀ host arg →
      run (rebase c σ) host arg ≡ run c (M.env σ host) (M.env σ arg)

    preservation : ∀ {Γ Δ a} (c : Code {Γ} a) (σ : S.Sub Δ Γ) →
                   PreservesRun c σ ≃ IndependentOn c σ
    preservation {Δ = Δ} c σ = pathToEquiv λ i → (host arg : M.Env Δ) →
      rebase-value c σ host arg i ≡ run c (M.env σ host) (M.env σ arg)
