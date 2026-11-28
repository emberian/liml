{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGuardedPatch where

open import Cubical.Foundations.Prelude hiding (fill)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing; map-Maybe)
open import Cubical.Data.Sigma.Base using (_×_)
open import GenerativeGuardedCertificate using (Code; Issue; split; pick; cases; missing-case; in-left; in-right; in-pick; in-case)

-- Each constructor retains the entire original sibling program. A lens
-- can change exactly one missing arm of an archived universal handler.
data Lens : Type where
  lo hi : Maybe Code → Lens
  west : Lens → Code → Lens
  east : Code → Lens → Lens
  picked : Bool → Lens → Lens
  in-lo : Lens → Maybe Code → Lens
  in-hi : Maybe Code → Lens → Lens

put : Lens → Maybe Code → Code
put (lo r) p = cases p r
put (hi l) p = cases l p
put (west f r) p = split (put f p) r
put (east l f) p = split l (put f p)
put (picked b f) p = pick b (put f p)
put (in-lo f r) p = cases (just (put f p)) r
put (in-hi l f) p = cases l (just (put f p))

old : Lens → Code
old f = put f nothing
fill : Lens → Code → Code
fill f p = put f (just p)

issue : Lens → Issue
issue (lo _) = missing-case false
issue (hi _) = missing-case true
issue (west f _) = in-left (issue f)
issue (east _ f) = in-right (issue f)
issue (picked b f) = in-pick b (issue f)
issue (in-lo f _) = in-case false (issue f)
issue (in-hi _ f) = in-case true (issue f)

Found : Code → Issue → Type
Found c e = Σ[ z ∈ Lens ] (old z ≡ c) × (issue z ≡ e)

find : (c : Code) (e : Issue) → Maybe (Found c e)
find (cases nothing r) (missing-case false) = just (lo r , refl , refl)
find (cases l nothing) (missing-case true) = just (hi l , refl , refl)
find (split l r) (in-left e) = map-Maybe (λ { (z , p , q) → west z r , cong (λ x → split x r) p , cong in-left q }) (find l e)
find (split l r) (in-right e) = map-Maybe (λ { (z , p , q) → east l z , cong (split l) p , cong in-right q }) (find r e)
find (pick false l) (in-pick false e) =
  map-Maybe (λ { (z , p , q) → picked false z , cong (pick false) p , cong (in-pick false) q }) (find l e)
find (pick true l) (in-pick true e) =
  map-Maybe (λ { (z , p , q) → picked true z , cong (pick true) p , cong (in-pick true) q }) (find l e)
find (cases (just l) r) (in-case false e) = map-Maybe
  (λ { (z , p , q) → in-lo z r , cong (λ x → cases (just x) r) p , cong (in-case false) q }) (find l e)
find (cases l (just r)) (in-case true e) = map-Maybe
  (λ { (z , p , q) → in-hi l z , cong (λ x → cases l (just x)) p , cong (in-case true) q }) (find r e)
find _ _ = nothing
