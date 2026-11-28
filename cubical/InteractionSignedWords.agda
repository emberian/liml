{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionSignedWords where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; iso)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Int using (ℤ; pos; negsuc; _+_; _-_; 0≢1-ℤ)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing; map-Maybe)
open import Cubical.Data.Maybe.Properties using (just-inj)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.Data.Empty.Base using (⊥)
import Cubical.HITs.S1.Base as Circle
import InteractionPacket as P
import OpenImageWire as W
-- Isomorphic payload types inherit canonical, prefix-decodable wire data.
via : ∀ {A B} → Iso A B → W.Codec B → W.Codec A
via e c = P.restrict c (Iso.fun e) (λ b → just (Iso.inv e b)) (λ a → cong just (Iso.leftInv e a))
  (λ b same → cong (Iso.fun e) (sym (just-inj _ _ same)) ∙ Iso.rightInv e b)

private
  sign : ℤ → Bool × ℕ
  sign (pos n) = false , n
  sign (negsuc n) = true , n
  read-sign : Bool × ℕ → ℤ
  read-sign (false , n) = pos n
  read-sign (true , n) = negsuc n

integer : W.Codec ℤ
integer = via (iso sign read-sign (λ { (false , _) → refl ; (true , _) → refl })
                                  (λ { (pos _) → refl ; (negsuc _) → refl })) (W.pair W.mark W.word)

loop-codec : W.Codec Circle.ΩS¹
loop-codec = via Circle.ΩS¹Isoℤ integer

