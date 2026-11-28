{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxClockFrame where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; true≢false)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Int using (ℤ; pos; negsuc; -_; _+_)
open import Cubical.Data.Nat.Base using (zero; suc)
open import Cubical.Data.Sum.Base using (inl; inr)
import Cubical.HITs.S1.Base as C
import ReflectedParametricGrowth
import ReflectedWinding

open ReflectedParametricGrowth.Clock using (reverse-clock; reverse-intLoop; fresh-winding)
open ReflectedParametricGrowth.Clock.E using (Grown)
module W = ReflectedWinding.Closed using (observe; replay; recover; carry-replay; count-replay)

-- Reflect a warrant's clock address before submitting it on the fresh port.
-- At the base the same operation negates a signed integer.
mirror : (x : C.S¹) → C.helix x → C.helix (reverse-clock x)
mirror x w = C.encode (reverse-clock x) (cong reverse-clock (C.decode x w))

mirror-base : (z : ℤ) → mirror C.base z ≡ - z
mirror-base z = cong C.winding (reverse-intLoop z) ∙ C.windingℤLoop (- z)

-- A selected response can resume precisely with the corresponding proof.
-- A fresh response uses the oppositely wound address as its guard.
Allowed : (x : C.S¹) → C.helix x → Grown x → Type₀
Allowed x w (inl v) = w ≡ v
Allowed x w (inr v) = mirror x w ≡ v

Frame : C.S¹ → Type₀
Frame x = Σ[ w ∈ C.helix x ] Σ[ r ∈ Grown x ] Allowed x w r

old fresh : (x : C.S¹) → C.helix x → Frame x
old x w = w , inl w , refl
fresh x w = w , inr (mirror x w) , refl

old-carry : ∀ {x y} (p : x ≡ y) (w : C.helix x) →
  subst Frame p (old x w) ≡ old y (subst C.helix p w)
old-carry p w = fromPathP {A = λ i → Frame (p i)}
  (λ i → old (p i) (subst-filler C.helix p w i))

fresh-carry : ∀ {x y} (p : x ≡ y) (w : C.helix x) →
  subst Frame p (fresh x w) ≡ fresh y (subst C.helix p w)
fresh-carry p w = fromPathP {A = λ i → Frame (p i)}
  (λ i → fresh (p i) (subst-filler C.helix p w i))

route : ℤ → C.ΩS¹
route n = cong W.observe (W.replay n)

frame-old : (n z : ℤ) → subst Frame (route n) (old C.base z) ≡ old C.base (z + n)
frame-old n z = old-carry (route n) z ∙ cong (old C.base) (W.carry-replay n z)

frame-fresh : (n z : ℤ) → subst Frame (route n) (fresh C.base z) ≡ fresh C.base (z + n)
frame-fresh n z = fresh-carry (route n) z ∙ cong (fresh C.base) (W.carry-replay n z)

private
  nonnegative : ℤ → Bool
  nonnegative (pos _) = true
  nonnegative (negsuc _) = false

  read-nonnegative : Grown C.base → Bool
  read-nonnegative (inl z) = nonnegative z
  read-nonnegative (inr z) = nonnegative z

zeroℤ oneℤ : ℤ
zeroℤ = pos zero
oneℤ = pos (suc zero)

-- At cut zero, the fresh zero is admissible. Reusing the same unshifted
-- response after one turn leaves no inhabitant of the continuation guard.
stale-fresh : Allowed C.base oneℤ (inr zeroℤ) → ⊥
stale-fresh h = true≢false (cong nonnegative (sym h ∙ mirror-base oneℤ))

-- At one cut a vat may copy an integer into the fresh channel verbatim.
-- The one-turn square fails for this particular rule. Consequently it
-- cannot be the base restriction of any clock-indexed resident operation.
no-copy-square : (subst Grown (route oneℤ) (inr zeroℤ) ≡
                  inr (subst C.helix (route oneℤ) zeroℤ)) → ⊥
no-copy-square sq = true≢false (cong read-nonnegative
  (sym (cong inr (W.carry-replay oneℤ zeroℤ)) ∙ sym sq ∙ fresh-winding oneℤ zeroℤ))

no-clockwise-copy : (f : (x : C.S¹) → C.helix x → Grown x) →
  ((w : ℤ) → f C.base w ≡ inr w) → ⊥
no-clockwise-copy f at-base = no-copy-square
  (cong (subst Grown p) (sym (at-base zeroℤ)) ∙ fromPathP
    {A = λ i → Grown (p i)} (λ i → f (p i) (subst-filler C.helix p zeroℤ i))
    ∙ at-base (subst C.helix p zeroℤ))
  where p = route oneℤ
