{-# OPTIONS --cubical --safe --guardedness #-}
module NativeReplyWinding where

open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Equiv using (_≃_; fiber; _∙ₑ_; isEquiv; equiv-proof)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma using (_×_; Σ-cong-equiv-snd)
open import Cubical.Data.Bool using (isSetBool)
open import Cubical.Data.Int using (ℤ; pos; negsuc; 0≢1-ℤ)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Maybe.Base using (just)
open import Cubical.HITs.S1 as S¹ using (S¹; base)
import Cubical.Foundations.Prelude as Path
open import ReplyUniverse
import ReplyUniverseProjection as Native
import NativeReplyRepresentation as Field
import NativeReplyEvidence as Source
import InteractionMachine as I
import InteractionFoliationRecovery as Recovery
import ResidentProtocol as RP

-- At this table the submitted numbers and their typed return coincide
-- with the executable worker. The indexed algebra enriches each admitted
-- occurrence with the actual path by which it arrived at the current clock.
table = fact 13 50 88 ∷ []
module C = Field.Clocked S¹ base (Native.Allowed table)
module E (t : S¹) = Source.At (C.J t)
module R = C.Algebras.Run (Source.formed {[]}) [] (λ _ → tt*)
words = Source.triple 47 88 88
Fixed = fiber R.packet words

native-return = Source.native-47
revoked-return = Source.revoked

unpack : Fixed ≃ (Σ[ t ∈ S¹ ] fiber (E.M.fields t (E.machine t)) words)
unpack = isoToEquiv (iso (λ { ((t , ρ) , same) → t , ρ , same })
                       (λ { (t , ρ , same) → (t , ρ) , same }) (λ _ → refl) (λ _ → refl))

Route : S¹ → Type
Route t = base ≡ t

permission : Native.Allowed table 13 50 88
permission = refl

routes : ∀ t → (C.J t 13 50 88 × C.J t 13 50 88) ≃ (Route t × Route t)
routes t = isoToEquiv (iso (λ { ((a , p) , (b , q)) → p , q })
  (λ { (p , q) → (permission , p) , (permission , q) }) (λ _ → refl)
  (λ { ((a , p) , (b , q)) i → (isSetBool _ _ permission a i , p) , (isSetBool _ _ permission b i , q) }))

-- As the clock moves both paths acquire the same suffix. Comparing the
-- second arrival against the first removes precisely the frame choice.
relative : (Σ[ t ∈ S¹ ] (Route t × Route t)) ≃ S¹.ΩS¹
relative = isoToEquiv (iso delta mark (λ d → sym (rUnit d)) erase)
  where
  delta : (Σ[ t ∈ S¹ ] (Route t × Route t)) → S¹.ΩS¹
  delta (t , p , q) = q ∙ sym p
  mark : S¹.ΩS¹ → Σ[ t ∈ S¹ ] (Route t × Route t)
  mark d = base , refl , d
  erase : ∀ u → mark (delta u) ≡ u
  erase (t , p , q) = Path.J
    (λ t p → (q : Route t) → mark (q ∙ sym p) ≡ (t , p , q))
    (λ q → cong mark (sym (rUnit q))) p q

-- The *entire* fiber of typed source histories (including possible clock
-- coordinates and the identification with all three supplied integers).
coordinates : Fixed ≃ ℤ
coordinates = unpack ∙ₑ Σ-cong-equiv-snd (λ t → E.word-pair t 47 88 ∙ₑ routes t)
  ∙ₑ relative ∙ₑ isoToEquiv S¹.ΩS¹Isoℤ

measure : R.History → ℤ
measure (t , ρ) = let n , first , last = E.inputs t ρ
  in S¹.winding (snd (snd last) ∙ sym (snd (snd first)))

measures : ∀ h → measure (fst h) ≡ fst coordinates h
measures ((t , ρ) , same) =
  sym (cong (λ fixed → measure (t , fst fixed)) (E.restore-receipt t 47 88 88 (ρ , same)))

run : ℤ → R.History
run z = base , E.supply base
  (47 , (88 , permission , refl) , (88 , permission , S¹.intLoop z))

packet-constant : ∀ z → R.packet (run z) ≡ words
packet-constant _ = refl

reads : ∀ z → measure (run z) ≡ z
reads z = cong S¹.winding (sym (rUnit (S¹.intLoop z))) ∙ S¹.windingℤLoop z

-- The extra integer is a complete invariant. For every result family on
-- it there is precisely one way to implement any fixed typed continuation
-- from the enriched receipt. This is semantic factorization, independent of
-- the choice of a source language in which to express that continuation.
with-offset : ∀ {j} (V : ℤ → Type j) → isEquiv (λ (f : (z : ℤ) → V z) (h : Fixed) → f (fst coordinates h))
with-offset V = Recovery.Universal.exact-pull (fst coordinates) (snd coordinates) V

-- Turn each completed source receipt into a live, typed request whose
-- legal next address depends on the actual relative winding it carries.
address-of : ℤ → Ty
address-of (pos n) = RGround (lit 13) (lit n)
address-of (negsuc n) = RGround (lit 14) (lit n)

offer-for : ∀ t → ℤ → E.M.Op t
offer-for t z = E.M.supply (address-of z)

screen : ∀ t → ℤ → (ws : Words) → I.Live (E.M.signature t) ws
I.offer (screen t z ws) = offer-for t z
I.react (screen t z ws) (v , admits) = screen t z (v ∷ ws)

tail : (t : S¹) → (ρ : E.Play t) → I.Live (E.M.signature t) (E.M.P.end t (E.machine t) ρ)
tail t ρ = screen t (measure (t , ρ)) _

-- The archived actions are the original typed transition system. No
-- extra request is made on the way to its proof-sensitive continuation.
module Dispatch (t : S¹) where
  module M = E.M t
  module Cut = I.Cuts {S = M.signature}

  mount : ∀ {j} {B : Words → Type j} {vs} (p : M.P.Program B vs) →
    ((ρ : M.P.Play p) → I.Live M.signature (M.P.end p ρ)) → I.Live M.signature vs
  mount (M.P.ret _) k = k tt*
  I.offer (mount (M.P.call op f) k) = op
  I.react (mount (M.P.call op f) k) a = mount (f a) (λ ρ → k (a , ρ))

  events : ∀ {j} {B : Words → Type j} {vs} (p : M.P.Program B vs) k →
    (ρ : M.P.Play p) → Cut.Prefix (mount p k)
  events (M.P.ret _) k ρ = Cut.here
  events (M.P.call op f) k (a , ρ) = Cut.event a (events (f a) (λ r → k (a , r)) ρ)

  reopen : ∀ {j} {B : Words → Type j} {vs} (p : M.P.Program B vs) k (ρ : M.P.Play p) →
    Path (Σ Words (I.Live M.signature))
      (Cut.cut (events p k ρ) , Cut.resume (events p k ρ)) (M.P.end p ρ , k ρ)
  reopen (M.P.ret _) k ρ = refl
  reopen (M.P.call op f) k (a , ρ) = reopen (f a) (λ r → k (a , r)) ρ

  resident = mount (E.machine t) (tail t)
  capture = events (E.machine t) (tail t)

  -- The request shown after capture is the resident's own next offer.
  opening : ∀ ρ → I.offer (Cut.resume (capture ρ)) ≡ offer-for t (measure (t , ρ))
  opening ρ = cong (λ (z : Σ Words (I.Live M.signature)) → I.offer (snd z))
    (reopen (E.machine t) (tail t) ρ)

-- A wire-only handler sees equal chronological inputs and the same native
-- result, yet these are genuinely different next commands at its source.
decode-display : E.M.Op base → ℤ
decode-display (E.M.supply (RGround (lit 13) (lit n))) = pos n
decode-display (E.M.supply (RGround (lit 14) (lit n))) = negsuc n
decode-display _ = pos 0

displayed : ∀ z → decode-display (I.offer (Dispatch.Cut.resume base (Dispatch.capture base (snd (run z))))) ≡ z
displayed (pos n) = cong decode-display (Dispatch.opening base (snd (run (pos n)))
  ∙ cong (offer-for base) (reads (pos n)))
displayed (negsuc n) = cong decode-display (Dispatch.opening base (snd (run (negsuc n)))
  ∙ cong (offer-for base) (reads (negsuc n)))

no-word-handler : (compute : Words → E.M.Op base) →
  ((z : ℤ) → compute (R.packet (run z)) ≡ I.offer (Dispatch.Cut.resume base (Dispatch.capture base (snd (run z))))) → ⊥
no-word-handler compute h = 0≢1-ℤ
  (sym (displayed (pos 0)) ∙ cong decode-display (sym (h (pos 0)) ∙ h (pos 1)) ∙ displayed (pos 1))
