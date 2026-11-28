{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGuardedPatchComplete where

open import Cubical.Foundations.Prelude hiding (fill)
open import Cubical.Data.Bool.Base using (false; true)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing; map-Maybe)
open import GenerativeGuardedPatch
open import GenerativeGuardedCertificate using (Code; split; cases; pick; missing-case; in-left; in-right; in-pick; in-case)

private
  lift-focus : ∀ {c e c′ e′ z} (f : Found c e → Found c′ e′) (promote : Lens → Lens)
    (section : (u : Found c e) → fst (f u) ≡ promote (fst u)) (out : Maybe (Found c e)) →
    map-Maybe fst out ≡ just z → map-Maybe fst (map-Maybe f out) ≡ just (promote z)
  lift-focus f promote section nothing path = cong (map-Maybe promote) path
  lift-focus f promote section (just u) path = cong just (section u) ∙ cong (map-Maybe promote) path

-- Finding the debt of an arbitrary missing branch recovers its exact
-- original context, including any choices or inactive siblings in it.
recovers : (z : Lens) → map-Maybe fst (find (old z) (issue z)) ≡ just z
recovers (lo r) = refl
recovers (hi nothing) = refl
recovers (hi (just x)) = refl
recovers (west z r) = lift-focus _ (λ u → west u r) (λ u → refl) (find (old z) (issue z)) (recovers z)
recovers (east l z) = lift-focus _ (east l) (λ u → refl) (find (old z) (issue z)) (recovers z)
recovers (picked false z) = lift-focus _ (picked false) (λ u → refl) (find (old z) (issue z)) (recovers z)
recovers (picked true z) = lift-focus _ (picked true) (λ u → refl) (find (old z) (issue z)) (recovers z)
recovers (in-lo z nothing) = lift-focus _ (λ u → in-lo u nothing) (λ u → refl) (find (old z) (issue z)) (recovers z)
recovers (in-lo z (just r)) = lift-focus _ (λ u → in-lo u (just r)) (λ u → refl) (find (old z) (issue z)) (recovers z)
recovers (in-hi nothing z) = lift-focus _ (in-hi nothing) (λ u → refl) (find (old z) (issue z)) (recovers z)
recovers (in-hi (just l) z) = lift-focus _ (in-hi (just l)) (λ u → refl) (find (old z) (issue z)) (recovers z)
