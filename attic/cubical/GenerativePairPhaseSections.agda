{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativePairPhaseSections where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; invEq; fiber)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Path using (PathP≃Path)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; Σ-cong-equiv-snd; fiberProjEquiv)
open import Cubical.Data.Unit.Base using (tt)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Bool.Base using (true)
open import Cubical.Data.Int.Base using (ℤ)
open import Cubical.HITs.S1 using (S¹; base; loop; Iso-basedΩS¹-ℤ)
import GenerativePairPhase as Phase

-- A section over all repairs is one chosen value and one coherence along
-- the generating loop. This is an equivalence of proof spaces also when
-- the coherence itself has nontrivial paths.
module Circle {ℓ} (P : S¹ → Type ℓ) where
  Cycle : P base → Type ℓ
  Cycle p = PathP (λ i → P (loop i)) p p

  encode : ((z : S¹) → P z) → Σ (P base) Cycle
  encode f = f base , (λ i → f (loop i))

  decode : Σ (P base) Cycle → (z : S¹) → P z
  decode (p , c) base = p
  decode (p , c) (loop i) = c i

  section : ((z : S¹) → P z) ≃ Σ (P base) Cycle
  section = isoToEquiv (iso encode decode (λ _ → refl)
    (λ f → funExt λ { base → refl ; (loop i) → refl }))

module At {ℓ} (Q : Phase.X.Full → Type ℓ) where
  private
    γ = Phase.old true
    reading : S¹ → Type ℓ
    reading z = Q (Phase.X.Predicate.restore γ (tt , z))
    module C = Circle reading using (Cycle; section)
  Saved = reading base
  Every = Phase.X.Predicate.every Q γ
  evaluate : Every → Saved
  evaluate f = f (tt , base)

  Fixed : Saved → Type ℓ
  Fixed p = subst reading loop p ≡ p

  private
    sections : Every ≃ Σ Saved C.Cycle
    sections = isoToEquiv (iso (λ all z → all (tt , z)) (λ f r → f (snd r))
      (λ _ → refl) (λ _ → refl)) ∙ₑ C.section

  classification : Every ≃ Σ Saved Fixed
  classification = sections ∙ₑ Σ-cong-equiv-snd (λ p → PathP≃Path (λ i → reading (loop i)) p p)

  pinned-line : (p : Saved) → fiber evaluate p ≃ C.Cycle p
  pinned-line p = Σ-cong-equiv-fst {B = λ u → fst u ≡ p} sections ∙ₑ
    invEquiv (fiberProjEquiv Saved C.Cycle p)

  -- Keeping a given saved proof leaves exactly its fixed-point witness
  -- under the phase winding, rather than an arbitrary new global section.
  pinned : (p : Saved) → fiber evaluate p ≃ Fixed p
  pinned p = pinned-line p ∙ₑ PathP≃Path (λ i → reading (loop i)) p p

module Paths = At Phase.Observation using (Saved; Fixed; classification)
no-fixed-path : (p : Paths.Saved) → Paths.Fixed p → ⊥
no-fixed-path p closed = Phase.no-coherent-section (invEq Paths.classification (p , closed))

-- A constant circle-valued continuation has infinitely many coherent
-- extensions even when its original value has already been fixed.
module Constant = At (λ _ → S¹) using (evaluate; pinned-line)
windings : (v : S¹) → fiber Constant.evaluate v ≃ ℤ
windings v = Constant.pinned-line v ∙ₑ isoToEquiv (Iso-basedΩS¹-ℤ v)
