{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedGuardedClock where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit.Base using (Unit)
open import Cubical.Data.Int using (ℤ; pos; 0≢1-ℤ)
open import Cubical.Data.Nat.Base using (zero; suc)
open import Cubical.Data.Empty.Base using (⊥)
import Cubical.HITs.S1.Base as Circle
import ReflectedGuardedReadback
import ReflectedRequestFixedClocks as Old

module R = ReflectedGuardedReadback.For Unit (λ _ _ → Unit)
module E = R.E
module V = R.At Old.G.ground
module S = E.G.O.S

NormalArchive = Σ[ x ∈ S.Key Old.G.Context ] E.Tree Old.G.Context x

-- This is the comparison on the *prior* archive, using its original
-- command rather than its coverage witness or an alternate clock model.
promote : Old.G.Archive → NormalArchive
promote (x , c , coverage) = x , R.read (R.existing c)

observe : NormalArchive → Circle.S¹
observe z = Old.G.C.first (V.V.exec (R.emit (snd z)) Old.G.env₀)

agrees : (z : Old.G.Archive) → observe (promote z) ≡ Old.G.read z
agrees (x , c , e) = cong Old.G.C.first
  (cong (λ t → V.V.exec t Old.G.env₀) (E.recover refl (E.include c)) ∙ V.V.old-correct c Old.G.env₀)

write : Circle.S¹ → NormalArchive
write s = promote (Old.R.write s)

retract : (s : Circle.S¹) → observe (write s) ≡ s
retract s = agrees (Old.R.write s) ∙ Old.R.retract s

faithful : (p q : Circle.ΩS¹) → cong write p ≡ cong write q → p ≡ q
faithful p q h = transport (λ i → cong (λ s → retract s i) p ≡ cong (λ s → retract s i) q)
                           (cong (cong observe) h)

-- The equality before promotion already has fixed identical endpoints.
-- Normalization into guarded decision trees preserves this distinction.
distinguishes : (n m : ℤ) → cong promote (Old.loopAt n) ≡ cong promote (Old.loopAt m) → n ≡ m
distinguishes n m h = sym (Circle.windingℤLoop n)
  ∙ cong Circle.winding (faithful (Circle.intLoop n) (Circle.intLoop m) h)
  ∙ Circle.windingℤLoop m

normal-archive-not-a-set : isSet NormalArchive → ⊥
normal-archive-not-a-set set = 0≢1-ℤ (distinguishes (pos zero) (pos (suc zero)) (set _ _ _ _))
