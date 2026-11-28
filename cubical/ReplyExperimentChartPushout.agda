{-# OPTIONS --cubical --safe --guardedness #-}
module ReplyExperimentChartPushout where

open import Cubical.Foundations.Prelude hiding (fill)
open import Cubical.Foundations.Equiv using (_≃_; isEquiv; idEquiv; _∙ₑ_; invEq; secEq; retEq)
open import Cubical.Foundations.HLevels using (isSet×; isSetRetract)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (EquivJ)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Properties using (+-zero; isSetℕ)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_) renaming (inl to left; inr to right)
open import Cubical.Data.Sum.Properties using (isSet⊎)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)
import ReplyExperimentChartCover as C
open C public using (Point; L; R)

leftBoundary rightBoundary : ℕ → Point
leftBoundary n = n , 0
rightBoundary n = 0 , n

seamPath : (n : ℕ) → L (leftBoundary n) ≡ R (rightBoundary n)
seamPath n i = n , +-zero n i

ChartPushout = Pushout leftBoundary rightBoundary

leftIn rightIn : Point → ChartPushout
leftIn = inl
rightIn = inr

realize : ChartPushout → Point
realize (inl l) = L l
realize (inr r) = R r
realize (push n i) = seamPath n i

private
  -- The pushout has one diagonal and two disjoint strict triangles.
  -- This retract establishes setness of the base space; the families
  -- in the descent theorem below have arbitrary homotopy level.
  Cells = ℕ ⊎ (Point ⊎ Point)

  cell : ChartPushout → Cells
  cell (inl (a , zero)) = left a
  cell (inl (a , suc k)) = right (left (a , k))
  cell (inr (zero , b)) = left b
  cell (inr (suc k , b)) = right (right (k , b))
  cell (push n i) = left n

  include : Cells → ChartPushout
  include (left n) = inl (n , 0)
  include (right (left (a , k))) = inl (a , suc k)
  include (right (right (k , b))) = inr (suc k , b)

  keep : (z : ChartPushout) → include (cell z) ≡ z
  keep (inl (a , zero)) = refl
  keep (inl (a , suc k)) = refl
  keep (inr (zero , b)) = push b
  keep (inr (suc k , b)) = refl
  keep (push n i) j = push n (i ∧ j)

  setPoint = isSet× isSetℕ isSetℕ
  setPushout = isSetRetract cell include keep (isSet⊎ isSetℕ (isSet⊎ setPoint setPoint))

  -- Passing between charts at an arbitrary equal image factors through
  -- the single boundary constructor at its recovered diagonal coordinate.
  cross : (l r : Point) → L l ≡ R r → leftIn l ≡ rightIn r
  cross (a , b) (c , d) p =
    (λ i → inl (a , b-zero i)) ∙ push a ∙ (λ i → inr (c-zero (~ i) , a-d i))
    where
    b-zero = fst (C.seam (a , b) (c , d) p)
    c-zero = fst (snd (C.seam (a , b) (c , d) p))
    a-d = snd (snd (C.seam (a , b) (c , d) p))

  pick : ∀ {x} → C.Left x ⊎ C.Right x → ChartPushout
  pick (left (l , _)) = inl l
  pick (right (r , _)) = inr r

  pick-realizes : ∀ {x} (o : C.Left x ⊎ C.Right x) → realize (pick o) ≡ x
  pick-realizes (left (_ , p)) = p
  pick-realizes (right (_ , p)) = p

  pick-left : ∀ {x} (o : C.Left x ⊎ C.Right x) (w : C.Left x) → pick o ≡ inl (fst w)
  pick-left {x} (left v) w = cong (λ e → leftIn (fst e)) (C.unique-left x v w)
  pick-left (right (r , p)) (l , q) = sym (cross l r (q ∙ sym p))

  pick-right : ∀ {x} (o : C.Left x ⊎ C.Right x) (w : C.Right x) → pick o ≡ inr (fst w)
  pick-right (left (l , p)) (r , q) = cross l r (p ∙ sym q)
  pick-right {x} (right v) w = cong (λ e → rightIn (fst e)) (C.unique-right x v w)

  locate : Point → ChartPushout
  locate x = pick (C.cover x)

  on-left : (l : Point) → locate (L l) ≡ inl l
  on-left l = pick-left (C.cover (L l)) (l , refl)

  on-right : (r : Point) → locate (R r) ≡ inr r
  on-right r = pick-right (C.cover (R r)) (r , refl)

  recover : (z : ChartPushout) → locate (realize z) ≡ z
  recover (inl l) = on-left l
  recover (inr r) = on-right r
  recover (push n i) =
    isProp→PathP (λ j → setPushout (locate (seamPath n j)) (push n j))
      (on-left (leftBoundary n)) (on-right (rightBoundary n)) i

chart-equivalence : ChartPushout ≃ Point
chart-equivalence = isoToEquiv (iso realize locate (λ x → pick-realizes (C.cover x)) recover)

module Sections {ℓ} (P : Point → Type ℓ) where
  Global = (x : Point) → P x

  Data = Σ[ l ∈ ((x : Point) → P (L x)) ] Σ[ r ∈ ((y : Point) → P (R y)) ]
    ((n : ℕ) → PathP (λ i → P (seamPath n i)) (l (leftBoundary n)) (r (rightBoundary n)))

  private
    OverPushout = (z : ChartPushout) → P (realize z)

    read : OverPushout → Data
    read s = (λ x → s (inl x)) , (λ y → s (inr y)) , (λ n i → s (push n i))

    fill : Data → OverPushout
    fill (l , r , h) (inl x) = l x
    fill (l , r , h) (inr y) = r y
    fill (l , r , h) (push n i) = h n i

    fill-read : (s : OverPushout) → fill (read s) ≡ s
    fill-read s = funExt λ { (inl _) → refl ; (inr _) → refl ; (push n i) → refl }

    precompose : Global ≃ OverPushout
    precompose .fst s z = s (realize z)
    precompose .snd = EquivJ
      (λ Z e → isEquiv (λ (s : Global) (z : Z) → s (e .fst z)))
      (idEquiv Global .snd) chart-equivalence

  -- Restriction takes a section along the actual chart inclusions and
  -- the actual seam. The inverse laws preserve the chosen seam witness.
  descent : Global ≃ Data
  descent = precompose ∙ₑ isoToEquiv (iso read fill (λ { (l , r , h) → refl }) fill-read)

  restrict : Global → Data
  restrict = descent .fst

  restrict-seam : (s : Global) (n : ℕ) → snd (snd (restrict s)) n ≡ (λ i → s (seamPath n i))
  restrict-seam s n = refl

  glue : Data → Global
  glue = invEq descent

  restrict-glue : (d : Data) → restrict (glue d) ≡ d
  restrict-glue = secEq descent

  glue-restrict : (s : Global) → glue (restrict s) ≡ s
  glue-restrict = retEq descent
