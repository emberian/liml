{-# OPTIONS --cubical --safe --guardedness #-}
module CircleAutomorphismSheets where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; isPropIsEquiv; _∙ₑ_; invEquiv; invEq; retEq)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv; invIso)
open import Cubical.Foundations.Univalence using (ua; univalenceIso)
open import Cubical.Functions.FunExtEquiv using (funExtIso)
open import Cubical.Data.Sigma.Properties using (isEmbeddingFstΣProp)
open import Cubical.Data.Int.Base using (ℤ)
open import Cubical.HITs.S1.Base as C using (S¹; base; loop)
open import Cubical.HITs.S1.Properties using (isGroupoidS¹)

-- Every continuous family of loops at the points of the circle is
-- determined by its value at base. The fibers of this loop family
-- are sets and rotation gives the inverse at every starting point.
private
  right-unit : (z : S¹) → z C.· base ≡ z
  right-unit base = refl
  right-unit (loop i) = refl

  extend : base ≡ base → (x : S¹) → x ≡ x
  extend p x = cong (λ z → z C.· x) p

  at-base : (p : base ≡ base) → extend p base ≡ p
  at-base p i j = right-unit (p j) i

  everywhere : (h : (x : S¹) → x ≡ x) (x : S¹) → extend (h base) x ≡ h x
  everywhere h base = at-base (h base)
  everywhere h (loop i) = C.isPropFamS¹ (λ x → extend (h base) x ≡ h x)
    (λ x → isGroupoidS¹ x x _ _) (at-base (h base)) i

probe : ((x : S¹) → x ≡ x) ≃ (base ≡ base)
probe = isoToEquiv (iso (λ h → h base) extend at-base (λ h → funExt (everywhere h)))

-- Equality of automorphisms can be inspected as equality of their
-- underlying functions; the proof of being an equivalence is a proposition.
winding : (idEquiv S¹ ≡ idEquiv S¹) ≃ ℤ
winding = (cong fst , isEmbeddingFstΣProp isPropIsEquiv)
  ∙ₑ isoToEquiv (invIso funExtIso) ∙ₑ probe ∙ₑ isoToEquiv C.ΩS¹Isoℤ

clock = ua (idEquiv S¹)
turns : (idEquiv S¹ ≡ idEquiv S¹) ≃ (clock ≡ clock)
turns = congEquiv (isoToEquiv (invIso univalenceIso))

classify : (clock ≡ clock) ≃ ℤ
classify = invEquiv turns ∙ₑ winding

rotate : S¹ → S¹ ≃ S¹
rotate z = (z C.·_) , C.rotIsEquiv z

write : ℤ → clock ≡ clock
write n = cong ua (cong rotate (C.intLoop n))

count : (n : ℤ) → fst classify (write n) ≡ n
count n = cong (fst winding) (retEq turns (cong rotate (C.intLoop n)))
  ∙ cong C.winding (λ i j → right-unit (C.intLoop n j) i) ∙ C.windingℤLoop n

complete : (q : clock ≡ clock) → write (fst classify q) ≡ q
complete q = invEq (congEquiv classify) (count (fst classify q))
