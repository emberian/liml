{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSquareTrack where

open import Cubical.Foundations.Prelude hiding (Square)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; isEquiv; isPropIsEquiv; invEq; secEq; fiber)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Empty.Base using (⊥)
open import GenerativeMaskDescent using (Pullback)
import GenerativeWorldSquare as Q

-- Both displayed views are singleton windows on a pointed overlap. A
-- candidate merge can still carry an arbitrary path at their common point.
module At {ℓ} {C : Type ℓ} (c : C) where
  Loop = c ≡ c
  anchor : Unit* {ℓ} → C
  anchor _ = c
  Matching = Pullback anchor anchor

  save : Loop → Matching
  save p = (tt* , tt*) , p

  private
    insert : Loop ≃ Matching
    insert = isoToEquiv (iso save snd (λ _ → refl) (λ _ → refl))
    read : Matching ≃ Loop
    read = isoToEquiv (iso snd save (λ _ → refl) (λ _ → refl))

  module Cone (U : Type ℓ) (track : U → Loop) where
    realize : U → Matching
    realize u = save (track u)

    -- With all four edge functions fixed, the chosen square is a pullback
    -- precisely when its recorded track classifies the union worlds.
    cartesian : isEquiv track ≃ isEquiv realize
    cartesian = isoToEquiv (iso
      (λ h → snd ((track , h) ∙ₑ insert))
      (λ h → snd ((realize , h) ∙ₑ read))
      (λ e → isPropIsEquiv realize _ e) (λ e → isPropIsEquiv track _ e))

    -- Admission for an actual submitted overlap loop observes this exact
    -- fiber, including paths between ways of reconstructing its origin.
    residual : (p : Loop) → fiber realize (save p) ≃ fiber track p
    residual p = isoToEquiv (iso
      (λ { (u , paid) → u , cong snd paid })
      (λ { (u , paid) → u , cong save paid })
      (λ _ → refl) (λ _ → refl))

    paid : isEquiv track → Q.Square U (Unit* {ℓ}) (Unit* {ℓ}) C
    paid h = Q.square anchor anchor (realize , fst cartesian h)

    captured : (h : isEquiv track) (u : U) → Q.track (paid h) u ≡ track u
    captured _ _ = refl

module Circle where
  import Cubical.HITs.S1.Base as C
  open import Cubical.Data.Int using (0≢1-ℤ)
  open import Cubical.Foundations.Equiv using (idEquiv)

  module Keep = At.Cone C.base C.ΩS¹ (λ p → p)
  module Forget = At.Cone C.base C.ΩS¹ (λ _ → refl)

  cartesian : Q.Square C.ΩS¹ (Unit* {ℓ-zero}) (Unit* {ℓ-zero}) C.S¹
  cartesian = Keep.paid (snd (idEquiv C.ΩS¹))

  -- Keep and Forget have the same erased west, east, left, and right
  -- maps. Lifting the once-around token separates the two cones.
  missing-turn : fiber Forget.realize (At.save C.base C.loop) → ⊥
  missing-turn (u , p) = 0≢1-ℤ (cong C.winding (cong snd p))

  collapsed-is-not-cartesian : isEquiv Forget.realize → ⊥
  collapsed-is-not-cartesian h = missing-turn (invEq e request , secEq e request)
    where
    e = Forget.realize , h
    request = At.save C.base C.loop
