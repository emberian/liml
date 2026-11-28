{-# OPTIONS --cubical --safe --guardedness #-}
module SignedClockOrbit where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; isEquiv; fiber; idEquiv; compEquiv; invEq; secEq; equivΠCod)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; invIso)
open import Cubical.Foundations.Univalence using (EquivJ)
open import Cubical.Data.Sigma using (Σ-cong-equiv-fst; fiberProjIso)
open import Cubical.Data.Nat.Base using (zero; suc)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; isOdd; _+_)
import Cubical.HITs.S1.Base as Circle
open import SignedClockReadout using (same-parity; module Readout)

-- Keep the actual edges. Eliminating this graph into a higher output
-- must interpret each two-turn identification by a path in that output.
data Orbit : Type where
  tick : ℤ → Orbit
  step : (z : ℤ) → tick (z + pos 2) ≡ tick z

phase : Orbit → Bool
phase (tick z) = isOdd z
phase (step z i) = same-parity z i

representative : Bool → Orbit
representative false = tick (pos 0)
representative true = tick (pos 1)

route : (z : ℤ) → representative (isOdd z) ≡ tick z
route (pos zero) = refl
route (pos (suc zero)) = refl
route (pos (suc (suc n))) = route (pos n) ∙ sym (step (pos n))
route (negsuc zero) = step (negsuc zero)
route (negsuc (suc zero)) = step (negsuc (suc zero))
route (negsuc (suc (suc n))) = route (negsuc n) ∙ step (negsuc (suc (suc n)))

-- Contraction all the way down the signed chain, including its action on
-- edges. The two central negative steps start at a representative.
route-step : (z : ℤ) →
  PathP (λ i → representative (same-parity z i) ≡ step z i)
        (route (z + pos 2)) (route z)
route-step (pos n) i = compPath-filler (route (pos n)) (sym (step (pos n))) (~ i)
route-step (negsuc zero) i j = step (negsuc zero) (i ∧ j)
route-step (negsuc (suc zero)) i j = step (negsuc (suc zero)) (i ∧ j)
route-step (negsuc (suc (suc n))) =
  compPath-filler (route (negsuc n)) (step (negsuc (suc (suc n))))

orbitIso : Iso Orbit Bool
Iso.fun orbitIso = phase
Iso.inv orbitIso = representative
Iso.rightInv orbitIso false = refl
Iso.rightInv orbitIso true = refl
Iso.leftInv orbitIso (tick z) = route z
Iso.leftInv orbitIso (step z i) = route-step z i

private
  -- Express dependent precomposition with its computational forward map.
  precompose : ∀ {ℓ} {A B : Type} (e : A ≃ B) (Y : B → Type ℓ) →
    isEquiv (λ (f : (b : B) → Y b) (a : A) → f (e .fst a))
  precompose {B = B} e Y =
    EquivJ (λ A e → isEquiv (λ (f : (b : B) → Y b) (a : A) → f (e .fst a)))
           (idEquiv _ .snd) e

module Descent {ℓ} (Y : Bool → Type ℓ) where
  open Readout Y hiding (classify)

  Sections = (t : Orbit) → Y (phase t)

  presentation : Iso Sections (Σ Before Pays)
  Iso.fun presentation f = (λ z → f (tick z)) , (λ z i → f (step z i))
  Iso.inv presentation (k , h) (tick z) = k z
  Iso.inv presentation (k , h) (step z i) = h z i
  Iso.rightInv presentation _ = refl
  Iso.leftInv presentation f i (tick z) = f (tick z)
  Iso.leftInv presentation f i (step z j) = f (step z j)

  -- Reindexing around the orbit followed by the graph's dependent
  -- eliminator computes restriction together with its canonical payments.
  total : After ≃ Σ Before Pays
  total = compEquiv ((λ f t → f (phase t)) , precompose (isoToEquiv orbitIso) Y)
                    (isoToEquiv presentation)

  classify : (k : Before) → fiber restrict k ≃ Pays k
  classify k = compEquiv (Σ-cong-equiv-fst {B = λ t → t .fst ≡ k} total)
                         (isoToEquiv (invIso (fiberProjIso Before Pays k)))

  pays-as-given : (k : Before) (p : fiber restrict k) → classify k .fst p ≡ necessary k p
  pays-as-given k (l , eq) = refl

  private
    canonical : (l : After) → Pays (restrict l)
    canonical l z i = l (same-parity z i)

    -- On a readout already pulled back from parity, replaying the signed
    -- chain only appends reflexive steps. Keep these unit laws as paths.
    canonical-replay : (l : After) (z : ℤ) →
      realizes (restrict l) (canonical l) z ≡ funExt⁻ (recovers l) (isOdd z)
    canonical-replay l (pos zero) = refl
    canonical-replay l (pos (suc zero)) = refl
    canonical-replay l (pos (suc (suc n))) = sym (rUnit _) ∙ canonical-replay l (pos n)
    canonical-replay l (negsuc zero) = refl
    canonical-replay l (negsuc (suc zero)) = refl
    canonical-replay l (negsuc (suc (suc n))) = sym (rUnit _) ∙ canonical-replay l (negsuc n)

    canonical-fiber : (l : After) →
      sufficient (restrict l) (necessary (restrict l) (l , refl)) ≡ (l , refl)
    canonical-fiber l =
      cong (sufficient (restrict l)) (substRefl {B = Pays} (canonical l))
      ∙∙ (λ i → recover (restrict l) , λ j z → canonical-replay l z i j)
      ∙∙ (λ i → recovers l i , λ j → restrict (recovers l (i ∨ j)))

  replay-lift : (k : Before) (witness : fiber restrict k) →
    sufficient k (necessary k witness) ≡ witness
  replay-lift k (l , h) =
    J (λ k h → sufficient k (necessary k (l , h)) ≡ (l , h)) (canonical-fiber l) h

  reconstruct-as-given : (k : Before) (h : Pays k) → sufficient k h ≡ invEq (classify k) h
  reconstruct-as-given k h = sym (cong (sufficient k) (secEq (classify k) h))
    ∙ replay-lift k (invEq (classify k) h)

  replay-payments : (k : Before) (h : Pays k) → necessary k (sufficient k h) ≡ h
  replay-payments k h = cong (necessary k) (reconstruct-as-given k h) ∙ secEq (classify k) h

-- The before-readout can be pointwise constant while its descent evidence
-- retains an independently chosen winding at every signed edge.
module CirclePayments where
  private
    module R = Readout (λ _ → Circle.S¹)
    module D = Descent (λ _ → Circle.S¹)
    still : R.Before
    still _ = Circle.base

  windings : fiber R.restrict still ≃ (ℤ → ℤ)
  windings = compEquiv (D.classify still) (equivΠCod λ _ → isoToEquiv Circle.ΩS¹Isoℤ)

  reconstruct : (ℤ → ℤ) → fiber R.restrict still
  reconstruct d = R.sufficient still (λ z → Circle.intLoop (d z))

  read-reconstructed : (d : ℤ → ℤ) (z : ℤ) → windings .fst (reconstruct d) z ≡ d z
  read-reconstructed d z =
    cong (λ h → Circle.winding (h z)) (D.replay-payments still (λ t → Circle.intLoop (d t)))
    ∙ Circle.windingℤLoop (d z)
