{-# OPTIONS --cubical --safe --guardedness #-}
module TwoCaseDescent where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; fiber; invEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (univalence)
open import Cubical.Data.Sigma using (ΣPathP; ΣPath≃PathΣ; Σ-cong-equiv-fst; Σ-cong-equiv-snd)
open import Cubical.Foundations.Path using (PathP≃Path)
open import Cubical.Foundations.Pointed.Base using (Pointed; _≃∙_)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.HITs.Pushout.Base using (Pushout)
import FiberGrowth
open import ResidentCustodyFork using (diagonal)

-- Two particular points of an arbitrary old fiber are glued to one new
-- point. Other old inputs and their possible higher identifications stay.
module Merge {a} {A : Type a} (cases : Bool → A) where
  fresh : Bool → Unit
  fresh _ = tt
  Grown = Pushout cases fresh

  module Observe {v} (V : Type v) (view : A → V) where
    private module G = FiberGrowth.Growth cases fresh (λ _ → V)
    Extensions = fiber G.restrict view

    private
      left-value = view (cases false)
      right-value = view (cases true)
      Common = fiber (λ (x : V) → x , x) (left-value , right-value)
      join : G.Residual view → Common
      join (w , seam) = w tt , (λ i → seam false (~ i) , seam true (~ i))
      separate : Common → G.Residual view
      separate (x , p) = (λ _ → x) , λ { false i → p (~ i) .fst ; true i → p (~ i) .snd }
      back : ∀ d → separate (join d) ≡ d
      back (w , g) = ΣPathP (refl , funExt (λ { false → refl ; true → refl }))

    -- No set assumption on the observable. A path between the two
    -- observed values pays for the identification; its higher choices
    -- are precisely the different ways to keep the whole old view.
    classified : Extensions ≃ (left-value ≡ right-value)
    classified = G.growth-obligations view ∙ₑ isoToEquiv (iso join separate (λ _ → refl) back) ∙ₑ diagonal left-value right-value

  module Entries {v} (P : A → Type v) where
    Extensions = Observe.Extensions (Type v) P
    witnesses : Extensions ≃ (P (cases false) ≃ P (cases true))
    witnesses = Observe.classified (Type v) P ∙ₑ univalence

  module Evidence {v} (P : A → Type v) (saved : (x : A) → P x) where
    old : A → Pointed v
    old x = P x , saved x
    Extensions = Observe.Extensions (Pointed v) old

    -- Shipping a proof as well as its statement requires an equivalence
    -- of the two fibers and a path from the mapped witness to its peer.
    preserves : Extensions ≃ (old (cases false) ≃∙ old (cases true))
    preserves = Observe.classified (Pointed v) old ∙ₑ invEquiv ΣPath≃PathΣ ∙ₑ
      Σ-cong-equiv-snd (λ p → PathP≃Path (λ i → p i) (saved (cases false)) (saved (cases true))) ∙ₑ
      Σ-cong-equiv-fst {B = λ e → e .fst (saved (cases false)) ≡ saved (cases true)} univalence
