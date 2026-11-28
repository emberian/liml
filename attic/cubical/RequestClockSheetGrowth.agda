{-# OPTIONS --cubical --safe --guardedness #-}
module RequestClockSheetGrowth where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; equivEq; fiber)
open import Cubical.Foundations.Univalence using (ua; uaInvEquiv; uaβ; pathToEquiv)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lUnit; rCancel)
open import Cubical.HITs.S1.Base as C using (S¹; base; loop)
open import Cubical.Data.Nat.Base using (zero; suc)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc)
open import Cubical.Data.Bool using (Bool; true; false; not; notEquiv; true≢false)
open import Cubical.Data.Empty.Base using (⊥)
import FaceAttachment
import RequestClockSheets as R

-- Add the face identifying a clockwise circuit with the reverse circuit.
-- This is the circle presentation of the real projective plane. Only the
-- generated old result loops will be classified below.
module G = FaceAttachment.Attach loop (sym loop)

turn : G.old base ≡ G.old base
turn = cong G.old loop

cover : G.Grown → Type₀
cover (G.old base) = Bool
cover (G.old (loop i)) = ua notEquiv i
cover (G.face i j) = reversible i j
  where
  reversible : ua notEquiv ≡ sym (ua notEquiv)
  reversible = cong ua (equivEq refl) ∙ uaInvEquiv notEquiv

-- The old universal integer counter cannot extend even as an arbitrary
-- higher policy. The Boolean two-sheeted counter above does extend:
-- carrying an old address clockwise and counterclockwise both flip it.
module Families = G.Policy (λ _ → Type₀)
integer-obstructed : fiber Families.restrict C.helix → ⊥
integer-obstructed ext = true≢false (cong positive (sym one
  ∙ cong (λ r → transport r (pos 0)) (fst (Families.exact C.helix) ext)
  ∙ C.windingℤLoop (negsuc 0)))
  where
  one : C.winding loop ≡ pos 1
  one = cong C.winding (lUnit loop) ∙ C.windingℤLoop (pos 1)
  positive : ℤ → Bool
  positive (pos _) = true
  positive (negsuc _) = false

two-turns : turn ∙ turn ≡ refl
two-turns = cong (turn ∙_) G.face ∙ rCancel turn

short : Bool → G.old base ≡ G.old base
short false = refl
short true = turn

advance : (b : Bool) → short b ∙ turn ≡ short (not b)
advance false = sym (lUnit turn)
advance true = two-turns

odd : ℤ → Bool
odd (pos zero) = false
odd (pos (suc n)) = not (odd (pos n))
odd (negsuc zero) = true
odd (negsuc (suc n)) = not (odd (negsuc n))

reduce : (n : ℤ) → cong G.old (C.intLoop n) ≡ short (odd n)
reduce (pos zero) = refl
reduce (pos (suc n)) = cong-∙ G.old (C.intLoop (pos n)) loop
  ∙ cong (_∙ turn) (reduce (pos n)) ∙ advance (odd (pos n))
reduce (negsuc zero) = sym G.face
reduce (negsuc (suc n)) = cong-∙ G.old (C.intLoop (negsuc n)) (sym loop)
  ∙ cong₂ _∙_ (reduce (negsuc n)) (sym G.face) ∙ advance (odd (negsuc n))

read : G.old base ≡ G.old base → Bool
read p = subst cover p false

read-short : (b : Bool) → read (short b) ≡ b
read-short false = transportRefl false
read-short true = uaβ notEquiv false

-- Extract the loop from the executed suspended continuation, before it
-- is encoded as an integer, and carry that very reply through growth.
result-loop : ℤ → base ≡ base
result-loop n = R.delivered-loop (R.live n)

private
  actual : (n : ℤ) → result-loop n ≡ C.intLoop n
  actual n = sym (C.decodeEncode base (result-loop n)) ∙ cong C.intLoop (R.delivers n)

grown : ℤ → G.old base ≡ G.old base
grown n = cong G.old (result-loop n)

normal : (n : ℤ) → grown n ≡ short (odd n)
normal n = cong (cong G.old) (actual n) ∙ reduce n

read-grown : (n : ℤ) → read (grown n) ≡ odd n
read-grown n = cong read (normal n) ∙ read-short (odd n)

-- Keep the actual higher space of equality certificates. The finite
-- parity observation decides whether a certificate is inhabited.
certificates : (m n : ℤ) → (grown m ≡ grown n) ≃ (short (odd m) ≡ short (odd n))
certificates m n = pathToEquiv (λ i → normal m i ≡ normal n i)

must-agree : (m n : ℤ) → grown m ≡ grown n → odd m ≡ odd n
must-agree m n e = sym (read-grown m) ∙ cong read e ∙ read-grown n

merge : (m n : ℤ) → odd m ≡ odd n → grown m ≡ grown n
merge m n e = normal m ∙ cong short e ∙ sym (normal n)
