{-# OPTIONS --cubical --safe --guardedness #-}
module NativeReplyWindingOrigin where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.GroupoidLaws using (rUnit; rCancel)
open import Cubical.Data.Int using (ℤ; pos; negsuc; _+_; -_; +Assoc; +Comm; -Dist+; -Cancel; inj-z+; 0≢1-ℤ)
open import Cubical.Data.Int.Properties using (pos0+)
open import Cubical.Data.List.Base using ([]; _∷_; _++_; [_]; map; rev)
open import Cubical.Data.List.Properties using (map++)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Maybe.Base using (Maybe; nothing)
import Cubical.HITs.S1.Base as S
import NativeReplyWinding as Source
import NativeReplyWindingDecoder as Decoder
import InteractionCircleAction as Clock
open import ReplyUniverse using (Words; Addr)

-- Keep the two original witness itineraries. Move their endpoints along
-- any common path into the current cut, which can vary around the circle.
route : Clock.Segments → S.ΩS¹
route [] = refl
route (n ∷ ns) = S.intLoop n ∙ route ns

relative-tape : Clock.Segments → Clock.Segments → Clock.Segments
relative-tape first second = second ++ map -_ (rev first)

private
  winds : ∀ ns → S.winding (route ns) ≡ Clock.degree ns
  winds [] = S.windingℤLoop (pos 0)
  winds (n ∷ ns) = S.winding-hom (S.intLoop n) (route ns)
    ∙ cong₂ _+_ (S.windingℤLoop n) (winds ns)

  append : ∀ p q → Clock.degree (p ++ q) ≡ Clock.degree p + Clock.degree q
  append [] q = pos0+ (Clock.degree q)
  append (n ∷ ns) q = cong (n +_) (append ns q) ∙ +Assoc n (Clock.degree ns) (Clock.degree q)

  inverse : ∀ p → Clock.degree (map -_ (rev p)) ≡ - Clock.degree p
  inverse [] = refl
  inverse (n ∷ ns) =
    cong Clock.degree (sym (map++ -_ (rev ns) [ n ])) ∙ append (map -_ (rev ns)) [ - n ]
    ∙ cong (_+ (- n)) (inverse ns) ∙ +Comm (- Clock.degree ns) (- n) ∙ sym (-Dist+ n (Clock.degree ns))

  winds-back : ∀ x → S.winding (sym x) ≡ - S.winding x
  winds-back x = inj-z+ {z = S.winding x}
    (sym (S.winding-hom x (sym x)) ∙ cong S.winding (rCancel x) ∙ S.windingℤLoop (pos 0)
      ∙ sym (-Cancel (S.winding x)))

  cancel-common : (a b : S.ΩS¹) {t : S.S¹} (s : S.base ≡ t) →
    (b ∙ s) ∙ sym (a ∙ s) ≡ b ∙ sym a
  cancel-common a b = J (λ t s → (b ∙ s) ∙ sym (a ∙ s) ≡ b ∙ sym a)
    (cong₂ (λ (q p : S.ΩS¹) → q ∙ sym p) (sym (rUnit b)) (sym (rUnit a)))

-- These are actual executions at [47,88,88], with the independent paths
-- carried by each admitted Ground(13,50) field.
history : ∀ first second {t} → S.base ≡ t → Source.R.History
history first second {t} move = t , Source.E.supply t
  (47 , (88 , Source.permission , route first ∙ move) ,
        (88 , Source.permission , route second ∙ move))

fixed : ∀ p q {t} (s : S.base ≡ t) → Source.R.packet (history p q s) ≡ Source.words
fixed _ _ _ = refl

degree-is-history : ∀ p q {t} (s : S.base ≡ t) →
  Clock.degree (relative-tape p q) ≡ Source.measure (history p q s)
degree-is-history p q s = append q (map -_ (rev p))
  ∙ cong₂ _+_ (sym (winds q)) (inverse p ∙ cong -_ (sym (winds p)) ∙ sym (winds-back (route p)))
  ∙ sym (S.winding-hom (route q) (sym (route p)))
  ∙ cong S.winding (sym (cancel-common (route p) (route q) s))

private
  same-code : ∀ z → Clock.Z.save z ≡ Decoder.header z
  same-code (pos n) = refl
  same-code (negsuc n) = refl

-- Forward the successful response payload of the circle service unchanged.
-- The reply resident rechecks the grant under the receiving cut.
degree-packet : ∀ p q {t} (s : S.base ≡ t) →
  Clock.eval (Clock.degree-request (relative-tape p q)) ≡ 1 ∷ Decoder.header (Source.measure (history p q s))
degree-packet p q s = Clock.run-degree (relative-tape p q) ∙ cong (1 ∷_)
  (same-code (Clock.degree (relative-tape p q)) ∙ cong Decoder.header (degree-is-history p q s))

forward : Words → Words → Maybe Addr
forward vs (1 ∷ payload) = Decoder.next-field Decoder.receiver vs payload
forward vs _ = nothing

resident-request : ∀ p q {t} (s : S.base ≡ t) vs →
  forward vs (Clock.eval (Clock.degree-request (relative-tape p q))) ≡ Decoder.mounted-request (history p q s)
resident-request p q s vs =
  cong (forward vs) (degree-packet p q s) ∙ Decoder.restores (history p q s) vs

-- With the numeric receipt fixed, every higher history (even a priori
-- arbitrary Cubical witness paths) has a finite authored representative.
-- One signed turn is enough, computed by the originator from its evidence.
taped : ∀ p q {t} (s : S.base ≡ t) → Source.Fixed
taped p q s = history p q s , fixed p q s

coordinate : ∀ p q {t} (s : S.base ≡ t) →
  fst Source.coordinates (taped p q s) ≡ Clock.degree (relative-tape p q)
coordinate p q s = sym (Source.measures (taped p q s)) ∙ sym (degree-is-history p q s)

private
  reflect-coordinate : (x y : Source.Fixed) → fst Source.coordinates x ≡ fst Source.coordinates y → x ≡ y
  reflect-coordinate x y h = sym (retEq Source.coordinates x) ∙ cong (invEq Source.coordinates) h
    ∙ retEq Source.coordinates y

canonical : ℤ → Source.Fixed
canonical z = taped [] [ z ] refl

covers : (x : Source.Fixed) → canonical (fst Source.coordinates x) ≡ x
covers x = reflect-coordinate (canonical (fst Source.coordinates x)) x (coordinate [] [ fst Source.coordinates x ] refl)

-- On the diagonal a simultaneous turn at both reads can be absorbed by
-- moving the clock. The individual absolute degree at a chosen base cut
-- therefore cannot be read continuously from even the full source receipt.
diagonal : ∀ {t} → S.base ≡ t → Source.Fixed
diagonal {t} s = (t , Source.E.supply t
  (47 , (88 , Source.permission , s) , (88 , Source.permission , s))) , refl

diagonal-moves : ∀ {t} (s : S.base ≡ t) → diagonal refl ≡ diagonal s
diagonal-moves = J (λ t s → diagonal refl ≡ diagonal s) refl

no-absolute-read : (absolute : Source.Fixed → ℤ) →
  ((p : S.ΩS¹) → absolute (diagonal p) ≡ S.winding p) → ⊥
no-absolute-read absolute agrees = 0≢1-ℤ
  (sym (S.windingℤLoop (pos 0)) ∙ sym (agrees refl)
    ∙ cong absolute (diagonal-moves (S.intLoop (pos 1)))
    ∙ agrees (S.intLoop (pos 1)) ∙ S.windingℤLoop (pos 1))
