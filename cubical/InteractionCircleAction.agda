{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionCircleAction where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; false; true; if_then_else_)
open import Agda.Builtin.Nat using (_==_)
open import Cubical.Data.Int using (ℤ; pos; _+_; _-_)
open import Cubical.Data.List.Base using (List; []; _∷_; map)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import Cubical.Data.Sigma.Base using (_×_)
import Cubical.HITs.S1.Base as Circle
import InteractionSignedWords as P
import OpenImageWire as W

-- The two input forms below are operations 0 and 3 of [41,1].
-- Each segment is signed. Its own place in the path stays observable.
Segments = List ℤ
PathCode = W.Block.counted P.integer
ApplyCode = W.pair W.mark (W.pair P.integer PathCode)
module PathPacket = W.Closed PathCode
module ApplyPacket = W.Closed ApplyCode
module Z = W.Closed P.integer

degree : Segments → ℤ
degree [] = pos 0
degree (z ∷ path) = z + degree path

act : Bool → ℤ → ℤ → ℤ
act false seed d = seed + d
act true seed d = seed - d

degree-request : Segments → W.Words
degree-request p = 41 ∷ 1 ∷ 0 ∷ PathPacket.save p
apply-request : Bool → ℤ → Segments → W.Words
apply-request side seed p = 41 ∷ 1 ∷ 3 ∷ ApplyPacket.save (side , seed , p)
ok : ℤ → W.Words
ok z = 1 ∷ Z.save z

private
  reply : ∀ {A : Type} → (A → ℤ) → Maybe A → W.Words
  reply f nothing = 2 ∷ []
  reply f (just a) = ok (f a)

-- Standalone specification of this projection of the word protocol.
eval : W.Words → W.Words
eval (tag ∷ 1 ∷ 0 ∷ w) = if tag == 41 then reply degree (PathPacket.load w) else 2 ∷ []
eval (tag ∷ 1 ∷ 3 ∷ w) = if tag == 41 then reply (λ (side , seed , p) → act side seed (degree p)) (ApplyPacket.load w) else 2 ∷ []
eval _ = 2 ∷ []

run-degree : (p : Segments) → eval (degree-request p) ≡ ok (degree p)
run-degree p = cong (reply degree) (PathPacket.load-save p)
run-apply : (side : Bool) (z : ℤ) (p : Segments) →
  eval (apply-request side z p) ≡ ok (act side z (degree p))
run-apply side z p = cong (reply (λ (s , k , v) → act s k (degree v))) (ApplyPacket.load-save (side , z , p))

paste : List Circle.ΩS¹ → Circle.ΩS¹
paste [] = refl
paste (p ∷ ps) = p ∙ paste ps

winding-path : (ps : List Circle.ΩS¹) → Circle.winding (paste ps) ≡ degree (map Circle.winding ps)
winding-path [] = Circle.windingℤLoop (pos 0)
winding-path (p ∷ ps) = Circle.winding-hom p (paste ps) ∙ cong (Circle.winding p +_) (winding-path ps)

-- This law starts with arbitrary Cubical paths and compares exact
-- response packets, including at every chosen segment prefix.
transport-bytes : (side : Bool) (z : ℤ) (paths : List Circle.ΩS¹) →
  eval (apply-request side z (map Circle.winding paths)) ≡ ok (act side z (Circle.winding (paste paths)))
transport-bytes side z paths =
  run-apply side z (map Circle.winding paths) ∙ cong (λ d → ok (act side z d)) (sym (winding-path paths))
