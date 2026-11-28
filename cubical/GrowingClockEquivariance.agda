{-# OPTIONS --cubical --safe --guardedness #-}
module GrowingClockEquivariance where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Data.Nat.Base using (zero; suc)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop; Σ-cong-equiv)
open import Cubical.Data.Int using (ℤ; pos; negsuc; sucℤ; predSuc; 0≢1-ℤ)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Empty.Base using (⊥)
import Cubical.HITs.S1.Base as Circle
import GrowingClockContinuations as G
import GrowingClockDescent as D

-- A later interaction can ask for the same proof at the next clock
-- tick. This requires equivariance of the chosen repair along an
-- actual transition of the source echo.
module At (warrant : ℤ) where
  open G.Echo warrant
  open D.At warrant using (module Display)

  Stable : Display.Survives → Type
  Stable h = (v : Ticket) → h (result (pos 1) v) ≡ h v

  Coherent = Σ Display.Survives Stable

  private
    invariant : ∀ {ℓ} {Y : Type ℓ} (f : ℤ → Y) → ((z : ℤ) → f (sucℤ z) ≡ f z) →
      (z : ℤ) → f z ≡ f (pos 0)
    invariant f h (pos zero) = refl
    invariant f h (pos (suc n)) = h (pos n) ∙ invariant f h (pos n)
    invariant f h (negsuc zero) = sym (h (negsuc zero))
    invariant f h (negsuc (suc n)) = sym (h (negsuc (suc n))) ∙ invariant f h (negsuc n)

    stable-prop : (h : Display.Survives) → isProp (Stable h)
    stable-prop h = isPropΠ (λ _ → Circle.isSetΩS¹ _ _)

    old-constant : (h : Display.Survives) → Stable h → (z : ℤ) → h (inl z) ≡ h (inl (pos 0))
    old-constant h s = invariant (λ z → h (inl z))
      λ z → sym (cong h (L.old-result-after-turn (pos 1) z)) ∙ s (inl z)

    fresh-constant : (h : Display.Survives) → Stable h → (z : ℤ) → h (inr z) ≡ h (inr (pos 0))
    fresh-constant h s = invariant (λ z → h (inr z)) λ z →
      sym (s (inr (sucℤ z))) ∙ cong h (L.fresh-result-after-turn (pos 1) (sucℤ z))
      ∙ cong (λ k → h (inr k)) (predSuc z)

  read : Coherent → ℤ × ℤ
  read (h , _) = Circle.winding (h (inl (pos 0))) , Circle.winding (h (inr (pos 0)))

  issue : ℤ × ℤ → Coherent
  issue (a , b) .fst (inl _) = Circle.intLoop a
  issue (a , b) .fst (inr _) = Circle.intLoop b
  issue (a , b) .snd (inl z) = cong (fst (issue (a , b))) (L.old-result-after-turn (pos 1) z)
  issue (a , b) .snd (inr z) = cong (fst (issue (a , b))) (L.fresh-result-after-turn (pos 1) z)

  -- Signed payment functions on the two channels reduce to one
  -- winding number per channel once this operation is available.
  stable-repairs : Coherent ≃ (ℤ × ℤ)
  stable-repairs = isoToEquiv eq
    where
    eq : Iso Coherent (ℤ × ℤ)
    eq .Iso.fun = read
    eq .Iso.inv = issue
    eq .Iso.rightInv (a , b) i = Circle.windingℤLoop a i , Circle.windingℤLoop b i
    eq .Iso.leftInv (h , s) = Σ≡Prop stable-prop (funExt along)
      where
      along : (v : Ticket) → fst (issue (read (h , s))) v ≡ h v
      along (inl z) = Circle.decodeEncode Circle.base (h (inl (pos 0))) ∙ sym (old-constant h s z)
      along (inr z) = Circle.decodeEncode Circle.base (h (inr (pos 0))) ∙ sym (fresh-constant h s z)

  -- This is an independently declared comparison between the two
  -- channels at the cut. Together with the internal clock transitions
  -- it connects the two orbits and identifies their windings.
  Cross : Coherent → Type
  Cross (h , _) = h (inl (pos 0)) ≡ h (inr (pos 0))

  joined-repairs : (Σ Coherent Cross) ≃ ℤ
  joined-repairs = Σ-cong-equiv {B' = λ nm → fst nm ≡ snd nm} stable-repairs
    (λ _ → congEquiv (isoToEquiv Circle.ΩS¹Isoℤ)) ∙ₑ isoToEquiv singleton
    where
    singleton : Iso (Σ (ℤ × ℤ) (λ nm → fst nm ≡ snd nm)) ℤ
    singleton .Iso.fun ((a , _) , _) = a
    singleton .Iso.inv a = (a , a) , refl
    singleton .Iso.rightInv _ = refl
    singleton .Iso.leftInv ((a , _) , p) i = (a , p i) , λ j → p (i ∧ j)

  -- A locally valid receipt which a later clock tick can distinguish.
  one-fresh-cut : Display.Survives
  one-fresh-cut (inl _) = refl
  one-fresh-cut (inr (pos zero)) = Circle.loop
  one-fresh-cut (inr (pos (suc _))) = refl
  one-fresh-cut (inr (negsuc _)) = refl

  next-tick-rejects : Stable one-fresh-cut → ⊥
  next-tick-rejects s = 0≢1-ℤ (cong Circle.winding
    (sym (cong one-fresh-cut (L.fresh-result-after-turn (pos 1) (pos 0))) ∙ s (inr (pos 0))))
