{-# OPTIONS --cubical --safe --guardedness #-}
module AuthoredMethodFields where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.List.Base using (List; []; _∷_)
import AuthoredResidentSyntax as F
import AuthoredResidentScope as Scope
import AuthoredMethodReceipt as Receipt

-- At a given cut the scalar reader emits ticket before badge. The
-- packet reader emits returned key before ticket, as the caller sees it.
words : F.Mode → Bool → Scope.Fields → List Bool
words F.scalar z (badge , ticket) = z ∷ ticket ∷ badge ∷ []
words F.packet z (key , ticket) = z ∷ key ∷ ticket ∷ []

fields-read : ∀ s key w a z (x : Receipt.At.Result s key w a z) →
  words s z (Scope.observe s key w a (z , x)) ≡ Receipt.At.read s key w a z x
fields-read F.scalar key w a z x = refl
fields-read F.packet key w a z x = refl

injective : ∀ s key w a z {x y : Receipt.At.Result s key w a z} →
  Scope.observe s key w a (z , x) ≡ Scope.observe s key w a (z , y) → x ≡ y
injective s key w a z {x} {y} eq = Receipt.At.injective s key w a z x y
  (sym (fields-read s key w a z x) ∙ cong (words s z) eq ∙ fields-read s key w a z y)
