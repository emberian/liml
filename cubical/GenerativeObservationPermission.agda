{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeObservationPermission where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)
import GenerativeObservationDispatch as Run

-- A vat adds capabilities to a particular method. On any identified
-- permissions the two installed decisions must glue. The spaces of
-- claims and their overlap may carry arbitrary higher paths.
record Chart (ℓ : Level) : Type (ℓ-suc ℓ) where
  field
    Old Fresh Seam : Type ℓ
    left : Seam → Old
    right : Seam → Fresh
    before : Old → Bool
    added : Fresh → Bool
    agrees : (s : Seam) → before (left s) ≡ added (right s)

  Grant = Pushout left right

  choose : Grant → Bool
  choose (inl x) = before x
  choose (inr y) = added y
  choose (push s i) = agrees s i

module _ {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module M = Run.Model Addr K T Answers using (Installation; Paid)

  install : (K → Addr → M.Paid → Chart ℓ) → M.Installation
  M.Installation.CanRead (install chart) c a k u h = Chart.Grant (chart c a (k , u , h))
  M.Installation.observe (install chart) c a k u h = Chart.choose (chart c a (k , u , h))
