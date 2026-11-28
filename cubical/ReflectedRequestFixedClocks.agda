{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedRequestFixedClocks where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.Int using (ℤ; pos; 0≢1-ℤ)
open import Cubical.Data.Nat.Base using (zero; suc)
open import Cubical.Data.Empty.Base using (⊥)
import Cubical.HITs.S1.Base as Circle
import ReflectedRequestArchive

-- One plain source name and one generating conversion suffice for the
-- obstruction; higher-dimensional primitive names are unnecessary here.
module G = ReflectedRequestArchive.For Unit (λ _ _ → Unit) tt Circle.S¹
                                      (λ _ → Circle.base) (λ _ _ _ → Circle.loop)
open G using (Archive; read)

nameOf : Circle.S¹ → G.O.S.Key G.Context
nameOf Circle.base = G.O.S.atom tt
nameOf (Circle.loop i) = G.O.S.equate tt tt tt i

name-value : (s : Circle.S¹) → G.val (nameOf s) ≡ s
name-value Circle.base = refl
name-value (Circle.loop j) i = Circle.loop j

module R = G.Section nameOf name-value
open R using (write; retract)

stationary-start : (s : Circle.S¹) → G.start (write s) ≡ Circle.base
stationary-start s = G.constant-start (nameOf s)

-- Paths have the identical covered archive, including its actual command,
-- warrant and callback, at both ends. Their observed request names wind.
faithful : (p q : Circle.ΩS¹) → cong write p ≡ cong write q → p ≡ q
faithful p q h = transport
  (λ i → cong (λ s → retract s i) p ≡ cong (λ s → retract s i) q)
  (cong (cong read) h)

loopAt : ℤ → write Circle.base ≡ write Circle.base
loopAt n = cong write (Circle.intLoop n)

distinct-turns : (n m : ℤ) → loopAt n ≡ loopAt m → n ≡ m
distinct-turns n m h = sym (Circle.windingℤLoop n)
  ∙ cong Circle.winding (faithful (Circle.intLoop n) (Circle.intLoop m) h)
  ∙ Circle.windingℤLoop m

no-set-readback : ∀ {ℓ} {A : Type ℓ} (set : isSet A) (code : Archive → A) →
  (∀ n m → cong code (loopAt n) ≡ cong code (loopAt m) → loopAt n ≡ loopAt m) → ⊥
no-set-readback set code recovers = 0≢1-ℤ (distinct-turns _ _
  (recovers (pos zero) (pos (suc zero)) (set _ _ _ _)))
