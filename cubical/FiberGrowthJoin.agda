{-# OPTIONS --cubical --safe --guardedness #-}
module FiberGrowthJoin where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; fiber; equivΠCod)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Path using (PathPIsoPath)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sigma using (Σ-cong-equiv-snd)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)
import FiberGrowth
open import ResidentCustodyFork using (diagonal)

-- A new common case can identify old cases that followed different
-- seams. The old inputs are comparable after arrival at the new case.
old : Bool → Bool
old v = v
fresh : Bool → Unit
fresh _ = tt

Joined = Pushout old fresh

module At {ℓ} (E : Joined → Type ℓ) where
  private module P = FiberGrowth.Growth old fresh E using (growth-obligations; restrict)

  arrive : ((b : Bool) → E (inl b)) → Bool → E (inr tt)
  arrive f b = transport (λ i → E (push b i)) (f b)

  private
    meet : (f : Bool → E (inr tt)) →
      (Σ[ u ∈ (Unit → E (inr tt)) ] ((b : Bool) → f b ≡ u tt))
        ≃ fiber (λ (v : E (inr tt)) → v , v) (f false , f true)
    meet f = isoToEquiv (iso take give (λ _ → refl) recover)
      where
      R = Σ[ u ∈ (Unit → E (inr tt)) ] ((b : Bool) → f b ≡ u tt)
      D = fiber (λ (v : E (inr tt)) → v , v) (f false , f true)
      take : R → D
      take (u , seam) = u tt , λ i → seam false (~ i) , seam true (~ i)
      give : D → R
      give (v , p) = (λ _ → v) , λ { false i → fst (p (~ i)) ; true i → snd (p (~ i)) }

      recover : (x : R) → give (take x) ≡ x
      recover (u , seams) i = funExt (λ { tt → refl }) i , λ b → sides b i
        where
        sides : (b : Bool) → snd (give (take (u , seams))) b ≡ seams b
        sides false = refl
        sides true = refl

  common : (f : (b : Bool) → E (inl b)) → fiber P.restrict f ≃ (arrive f false ≡ arrive f true)
  common f = P.growth-obligations f
    ∙ₑ Σ-cong-equiv-snd (λ u → equivΠCod (λ b → isoToEquiv (PathPIsoPath (λ i → E (push b i)) (f b) (u tt))))
    ∙ₑ meet (arrive f) ∙ₑ diagonal (arrive f false) (arrive f true)
