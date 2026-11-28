{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedFaceRegraft where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; invEq; secEq; fiber)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.HITs.S1.Base as C using (S¹; base; loop)
open import Cubical.Data.Int.Base using (ℤ)
open import Cubical.Data.Unit.Base using (tt*)
import FaceMonodromy
import CircleAutomorphismSheets as K
import ReflectedRequestClockSheetSource as S
import ReflectedRequestClockSheets as W
import RequestClockSheets as R

-- Every old case already has the same circle of receipts. Adding a face
-- that reverses a run adds no point and changes none of the old receipts.
-- A regraft still must say what happens to every receipt around that face.
module A = FaceMonodromy.At loop (λ _ → S¹)
Regrafts = fiber A.F.restrict (λ _ → S¹)

private
  stationary : (x : S¹) → A.carry (A.carry x) ≡ x
  stationary x = transportRefl (A.carry x) ∙ transportRefl x

abstract
  measure : Regrafts ≃ ℤ
  measure = A.all-regrafts
    ∙ₑ pathToEquiv (λ i → (x : S¹) → stationary x i ≡ x)
    ∙ₑ K.probe ∙ₑ isoToEquiv C.ΩS¹Isoℤ

-- Open a closed, reflected identity term as the missing proof. All
-- relative extensions can be paid this way. The chosen integer changes
-- the actual retrieved receipt on the face of the regrafted family.
install : S.Written → Regrafts
install t = invEq measure (fst S.classify (S.M.val t tt*))

resident-observation : (t : S.Written) →
  R.read-delivery (W.install (S.M.val t tt*)) ≡ fst measure (install t)
resident-observation t = W.observe t ∙ sym (secEq measure (fst S.classify (S.M.val t tt*)))

installed-count : (n : ℤ) → fst measure (install (S.emit n)) ≡ n
installed-count n = secEq measure (fst S.classify (S.M.val (S.emit n) tt*)) ∙ S.count n

pay : (r : Regrafts) → fiber install r
pay r = S.emit (fst measure r) ,
  invEq (congEquiv {x = install (S.emit (fst measure r))} {y = r} measure)
        (installed-count (fst measure r))
  where open import Cubical.Foundations.Equiv.Properties using (congEquiv)

distinct : (m n : ℤ) → install (S.emit m) ≡ install (S.emit n) → m ≡ n
distinct m n h = sym (installed-count m) ∙ cong (fst measure) h ∙ installed-count n
