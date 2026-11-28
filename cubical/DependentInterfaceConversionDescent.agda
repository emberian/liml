{-# OPTIONS --cubical --safe --guardedness #-}
module DependentInterfaceConversionDescent where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; invEq; secEq; equivΠCod; fiber; isEquiv)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Path using (compPathrEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; Σ-cong-equiv-snd)
import PureLambdaNormal as L
import PureLambdaStructure as St
import DependentInterfaceTrackedConversion
import InteractionFoliationRecovery as Recovery

module Model {ℓ} (K T : Type ℓ) where
  module C = DependentInterfaceTrackedConversion.Model K T
  module I = C.I
  module D = C.D

  module Along {Γ Δ a} {Ω : I.Context Γ} {Θ : I.Context Δ}
    (θ : I.Map Ω Θ) (A : I.Family Ω a) where
    module U = C.Tracked θ A
    module O = U.O
    module B = U.B

    module Conversion (x y : O.Raw) (e : fst x L.≈ fst y) where
      written = St.subst-eq (I.syntax-map θ) e
      src = I.substitute {A = A} θ x
      dst = I.substitute {A = A} θ y

      Before : I.World Ω → Type ℓ
      Before w = PathP (λ j → A w (D.sound e (I.env Ω w) j)) (snd x w) (snd y w)

      After : I.World Θ → Type ℓ
      After δ = PathP (λ j → A (I.on θ δ) (D.sound written (I.env Θ δ) j)) (snd src δ) (snd dst δ)

      -- A fixed receiving cut retains the entire space of proofs of this
      -- conversion. Reversing its measured tracking path brings back the
      -- warrant at either end as well as the identification between them.
      carry : (δ : I.World Θ) → Before (I.on θ δ) → After δ
      carry δ h j = subst (A (I.on θ δ)) (λ k → C.tracked-conversion θ e δ (~ k) j) (h j)

      carry-equiv : (δ : I.World Θ) → isEquiv (carry δ)
      carry-equiv δ = subst isEquiv (funExt (λ h → fromPathP {A = λ i → family i} (carry-filler h)))
        (snd (pathToEquiv family))
        where
        F = A (I.on θ δ)
        route = C.tracked-conversion θ e δ
        family : Before (I.on θ δ) ≡ After δ
        family i = PathP (λ j → F (route (~ i) j))
          (subst-filler F (sym (I.value-sub θ (fst x) δ)) (snd x (I.on θ δ)) i)
          (subst-filler F (sym (I.value-sub θ (fst y) δ)) (snd y (I.on θ δ)) i)
        carry-filler : (h : Before (I.on θ δ)) → PathP (λ i → family i) h (carry δ h)
        carry-filler h i j = subst-filler F (λ k → route (~ k) j) (h j) i

      module Rebuild = Recovery.Along (I.on θ) Before After carry

      private
        source-section : O.Over x y e ≃ Rebuild.Policy
        source-section = isoToEquiv (iso (λ h w i → h i w) (λ h i w → h w i)
          (λ _ → refl) (λ _ → refl))
        loaded-section : B.Over src dst written ≃ Rebuild.Local
        loaded-section = isoToEquiv (iso (λ h w i → h i w) (λ h i w → h w i)
          (λ _ → refl) (λ _ → refl))

      -- Renaming the cuts by an equivalence preserves all conversions and
      -- their higher equalities, even if each cut has its own external track.
      reversible : isEquiv (I.on θ) → isEquiv (U.pull-over x y e)
      reversible route = snd (source-section
        ∙ₑ ((λ h δ → h (I.on θ δ)) , Recovery.Universal.exact-pull (I.on θ) route Before)
        ∙ₑ equivΠCod (λ δ → carry δ , carry-equiv δ)
        ∙ₑ invEquiv loaded-section)

      -- Fix the actual received conversion. At each original cut supply a
      -- single witness relating its warrants. For every origin of that cut
      -- the witness travels back along the origin path, then along the
      -- measured tracking path, and must agree with the received witness.
      -- The requirement ranges over the full homotopy fiber of the world map.
      obligations : (saved : B.Over src dst written) →
        fiber (U.pull-over x y e) saved ≃
        ((w : I.World Ω) → Rebuild.Payment (fst loaded-section saved) w)
      obligations saved = isoToEquiv (iso
        (λ { (h , fit) → (λ w i → h i w) , (λ j δ i → fit j i δ) })
        (λ { (h , fit) → (λ i w → h w i) , (λ j i δ → fit j δ i) })
        (λ _ → refl) (λ _ → refl))
        ∙ₑ Rebuild.exact (fst loaded-section saved)

      fresh : (saved : B.Over src dst written) (w : I.World Ω) →
        (fiber (I.on θ) w → ⊥) → Rebuild.Payment (fst loaded-section saved) w ≃ Before w
      fresh saved = Rebuild.fresh (fst loaded-section saved)

      -- An archived client can store equality of the two complete normal
      -- packages. Decoding its proof before recovery preserves the same
      -- solution space, including the agreement that the archive was restored.
      before-normal = O.coherent-over x y e
        (λ w → C.H.normalization-square e (I.env Ω w))
      after-normal = B.coherent-over src dst written
        (λ δ → C.H.normalization-square written (I.env Θ δ))

      pull-normal : O.normalize x ≡ O.normalize y → B.normalize src ≡ B.normalize dst
      pull-normal h = fst after-normal (U.pull-over x y e (invEq before-normal h))

      normal-obligations : (saved : B.normalize src ≡ B.normalize dst) →
        fiber pull-normal saved ≃
        ((w : I.World Ω) → Rebuild.Payment (fst loaded-section (invEq after-normal saved)) w)
      normal-obligations saved =
        Σ-cong-equiv-fst {B = λ h → fst after-normal (U.pull-over x y e h) ≡ saved}
          (invEquiv before-normal)
        ∙ₑ Σ-cong-equiv-snd (λ h → compPathrEquiv (sym (secEq after-normal saved))
          ∙ₑ invEquiv (congEquiv after-normal))
        ∙ₑ obligations (invEq after-normal saved)
