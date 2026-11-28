{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRegraftUniversality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Unit.Base using (Unit*; tt*; tt)
open import Cubical.Data.Bool.Base using (true; false)
import PureLambdaSyntax as L
import GenerativeAnnotation as N
import GenerativeAnnotatedScope as C
import GenerativeSupportMask as M
import GenerativeSharedSlotChart
import GenerativeCaptureSquare
open import GenerativeSupportClosure using (Closed)

private
  Γ = L.∅ L.▻ L.key L.▻ L.key L.▻ L.key
  names : C.ScopeCode Γ
  names = C.snocC (C.snocC (C.snocC C.rootC N.nameC) N.nameC) N.nameC
  shared-key : N.ExprCode Γ L.key
  shared-key = N.varC (L.vs (L.vs L.vz))
  grant = N.replyC shared-key
  west east : M.Mask Γ
  west = M.mark (M.mark (M.mark M.nil true) true) false
  east = M.mark (M.mark (M.mark M.nil true) false) true
  h : Closed names west
  h = (tt , tt) , (tt , tt)
  k : Closed names east
  k = (tt , tt) , ((tt , tt) , tt)
  p : M.usedF grant M.⊆ west
  p = ((tt , tt) , tt) , tt
  q : M.usedF grant M.⊆ east
  q = ((tt , tt) , tt) , tt
  well : C.Well (C.snocC names grant)
  well = (((tt , tt) , tt) , tt) , tt

  on-paths : ∀ {ℓ} {A B : Type ℓ} (e : A ≃ B) (u v : A) →
    (u ≡ v) ≃ (fst e u ≡ fst e v)
  on-paths e u v = congEquiv e

-- Both raw coordinate types are contractible. The two views retain
-- distinct private declarations and one shared funded reply. Its
-- evidence may be any type, at any universe level.
module Family {ℓ} (X : Type ℓ) where
  private
    module Prev = GenerativeCaptureSquare.Model.At (Unit* {ℓ}) (Unit* {ℓ}) (λ _ _ → X)
      names west east h k using (W; E)
    west-run : Prev.W
    west-run = (tt* , tt* , tt*) , tt* , tt*
    east-run : Prev.E
    east-run = (tt* , tt* , tt*) , tt* , tt*

    module Prepare = GenerativeSharedSlotChart.Model.Newest.Arrivals (Unit* {ℓ}) (Unit* {ℓ}) (λ _ _ → X)
      names grant west east h k p q west-run east-run tt* tt*
      using (prepare-west; prepare-east; Merges; Shared; compare; west-end; east-end)

  open Prepare public using (Merges) renaming (prepare-west to western; prepare-east to eastern)

  private
    extract : Prepare.Shared ≃ X
    extract = isoToEquiv (iso (λ w → snd (snd w))
      (λ x → (tt* , tt* , tt*) , tt* , x) (λ _ → refl) (λ _ → refl))

  represents : (x y : X) → Merges x y ≃ (x ≡ y)
  represents x y = Prepare.compare x y
    ∙ₑ on-paths extract (Prepare.west-end x) (Prepare.east-end y)
