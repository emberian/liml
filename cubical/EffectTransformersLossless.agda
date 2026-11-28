{-# OPTIONS --cubical --safe --guardedness #-}
module EffectTransformersLossless where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; isEquiv; invEquiv; invEq; secEq; retEq; equivΠ'; equivΠCod; _∙ₑ_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
import EffectTransformers as ET

-- Test fixed interaction shapes: editing the shape itself may still lose
-- information. Does the transformation preserve all the possible ways to
-- decorate this particular interaction with dependent return evidence?
module At {w s p t q} {W : Type w} (C : ET.Container W s p) (D : ET.Container W t q)
          (m : ET.Between.Strategy C D) (shape : ET.Container.Shape C) where
  private module L = ET.At C
  private module R = ET.At D
  private module T = ET.Between C D

  Previous = L.Pos shape
  Current = R.Pos (m shape .fst)
  back : Current → Previous
  back v = fst (m shape .snd v)
  clock : (v : Current) → L.end shape (back v) ≡ R.end (m shape .fst) v
  clock v = snd (m shape .snd v)

  edit : ∀ {a} (F : W → Type a) →
    ((u : Previous) → F (L.end shape u)) → ((v : Current) → F (R.end (m shape .fst) v))
  edit F k = snd (T.execute m F (shape , k))

  preserves : isEquiv back → ∀ {a} (F : W → Type a) → isEquiv (edit F)
  preserves e F = subst isEquiv (λ i k v → subst F (clock v) (point k v i)) (translate .snd)
    where
    Labels = λ u → F (L.end shape u)
    rebase : ((v : Current) → Labels (back v)) ≃ ((u : Previous) → Labels u)
    rebase = equivΠ' {B = λ v → Labels (back v)} {B' = Labels} (back , e)
               (λ h → pathToEquiv (cong Labels h))
    point : (k : (u : Previous) → Labels u) (v : Current) → invEq rebase k v ≡ k (back v)
    point k v = cong (invEq here) (sym (transportRefl (k (back v)))) ∙ retEq here (k (back v))
      where here = pathToEquiv (refl {x = Labels (back v)})
    translate = invEquiv rebase ∙ₑ equivΠCod (λ v → pathToEquiv (cong F (clock v)))

  -- If every return family survives, just two constant families suffice
  -- to recover an inverse to the choice of receipts. One names each new
  -- receipt, the other checks that all old receipts were accounted for.
  detects : isEquiv (edit (λ _ → Previous)) → isEquiv (edit (λ _ → Current)) → isEquiv back
  detects old new = snd (isoToEquiv (iso back forward (funExt⁻ back-forward) (funExt⁻ section)))
    where
    pre : ∀ {a} (X : Type a) → (Previous → X) → Current → X
    pre X f v = f (back v)
    to-pre : ∀ {a} (X : Type a) → isEquiv (edit (λ _ → X)) → isEquiv (pre X)
    to-pre X = subst isEquiv (λ i f v → transportRefl (f (back v)) i)
    old-test : (Previous → Previous) ≃ (Current → Previous)
    old-test = pre Previous , to-pre Previous old
    new-test : (Previous → Current) ≃ (Current → Current)
    new-test = pre Current , to-pre Current new
    forward : Previous → Current
    forward = invEq new-test (λ v → v)
    section : (λ v → forward (back v)) ≡ (λ v → v)
    section = secEq new-test (λ v → v)
    same : pre Previous (λ u → back (forward u)) ≡ pre Previous (λ u → u)
    same i v = back (section i v)
    back-forward : (λ u → back (forward u)) ≡ (λ u → u)
    back-forward = sym (retEq old-test (λ u → back (forward u))) ∙
                 cong (invEq old-test) same ∙ retEq old-test (λ u → u)

  module Descent {a} (F : W → Type a) (observed : (v : Current) → F (R.end (m shape .fst) v)) where
    open import Cubical.Foundations.Equiv using (fiber)
    open import Cubical.Foundations.Equiv.Properties using (equivAdjointEquiv)
    open import Cubical.Foundations.HLevels using (Π-contractDom)
    open import Cubical.Functions.FunExtEquiv using (funExtEquiv)
    open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-snd)
    import Cubical.Data.Empty as Empty

    Labels : Previous → Type a
    Labels u = F (L.end shape u)

    -- Move the observed label back along the program's own endpoint path.
    old-at : (v : Current) → Labels (back v)
    old-at v = invEq (pathToEquiv (cong F (clock v))) (observed v)

    Compatible : (u : Previous) → Labels u → Type _
    Compatible u z = (inc : fiber back u) →
      PathP (λ i → Labels (inc .snd i)) (old-at (inc .fst)) z

    Local : Previous → Type _
    Local u = Σ (Labels u) (Compatible u)

    private
      module Use (k : (u : Previous) → Labels u) where
        transport-back : (v : Current) → (edit F k v ≡ observed v) ≃ (old-at v ≡ k (back v))
        transport-back v =
          invEquiv (equivAdjointEquiv (pathToEquiv (cong F (clock v))))
          ∙ₑ isoToEquiv (iso sym sym (λ _ → refl) (λ _ → refl))

        along : (v : Current) → singl (back v) → Type a
        along v (u , h) = PathP (λ i → Labels (h i)) (old-at v) (k u)

        all-incidences : (edit F k ≡ observed) ≃ ((u : Previous) → Compatible u (k u))
        all-incidences =
          invEquiv funExtEquiv
          ∙ₑ equivΠCod (λ v → transport-back v ∙ₑ
               invEquiv (Π-contractDom {B = along v} (isContrSingl (back v))))
          ∙ₑ isoToEquiv (iso (λ f u h → f (fst h) (u , snd h))
                             (λ f v h → f (fst h) (v , snd h))
                             (λ _ → refl) (λ _ → refl))

    -- Exact space of original assignments compatible with one particular
    -- edited assignment, including all choices of its equality receipt.
    -- At each old receipt choose one value and reconcile every observed
    -- label seated above it through its specified incidence.
    reconstruct : fiber (edit F) observed ≃ ((u : Previous) → Local u)
    reconstruct = Σ-cong-equiv-snd Use.all-incidences
                  ∙ₑ isoToEquiv (iso (λ { (k , h) u → k u , h u })
                                     (λ f → (λ u → fst (f u)) , λ u → snd (f u))
                                     (λ _ → refl) (λ _ → refl))

    -- A culled receipt leaves exactly one unconstrained original value.
    unseen : (u : Previous) → (fiber back u → Empty.⊥) → Local u ≃ Labels u
    unseen u absent = isoToEquiv (iso fst (λ z → z , λ h → Empty.rec (absent h))
      (λ _ → refl) (λ { (z , f) i → z , λ h → Empty.rec {A = Empty.rec (absent h) ≡ f h} (absent h) i }))
