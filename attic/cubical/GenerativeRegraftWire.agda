{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRegraftWire where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEq; invEquiv; retEq; secEq)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Int using (ℤ; discreteℤ)
open import Cubical.Data.List.Base using (List; []; _∷_; map)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing; map-Maybe)
open import Cubical.Data.Maybe.Properties using (¬nothing≡just)
open import Cubical.Data.Nat.Base using (zero; suc)
import Cubical.Data.Empty.Base as Empty
open import Cubical.Relation.Nullary using (Discrete; EquivPresDec)
import Cubical.HITs.S1.Base as S
import InteractionCircleAction as Word
open import OpenImageWire using (Words)
import GenerativeRegraftUniversality
import GenerativeRegraftHelix as Dial

private module V = GenerativeRegraftUniversality.Family S.S¹ using (Merges; represents)
Merge = V.Merges S.base S.base
coordinates : Merge ≃ ℤ
coordinates = V.represents S.base S.base ∙ₑ isoToEquiv S.ΩS¹Isoℤ

-- At this fixed returning cut individual paid receipts have complete
-- portable representatives. Arbitrarily moving cuts lack a uniform
-- chooser, as GenerativeRegraftDecision.Circle.no-decider proves.
distinct : Discrete Merge
distinct m n = EquivPresDec (invEquiv (congEquiv coordinates))
  (discreteℤ (fst coordinates m) (fst coordinates n))

emit : Merge → Words
emit m = Word.ok (fst coordinates m)

reopen : Words → Maybe Merge
reopen (1 ∷ bs) = map-Maybe (invEq coordinates) (Word.Z.load bs)
reopen _ = nothing

reopens : (m : Merge) → reopen (emit m) ≡ just m
reopens m = cong (map-Maybe (invEq coordinates)) (Word.Z.load-save (fst coordinates m))
  ∙ cong just (retEq coordinates m)

private
  decode-encode : (a : Maybe ℤ) → map-Maybe (fst coordinates) (map-Maybe (invEq coordinates) a) ≡ a
  decode-encode nothing = refl
  decode-encode (just z) = cong just (secEq coordinates z)

canonical : (bytes : Words) (m : Merge) → reopen bytes ≡ just m → emit m ≡ bytes
canonical [] _ h = Empty.rec (¬nothing≡just h)
canonical (zero ∷ _) _ h = Empty.rec (¬nothing≡just h)
canonical (suc (suc _) ∷ _) _ h = Empty.rec (¬nothing≡just h)
canonical (1 ∷ bs) m h = cong (1 ∷_) (Word.Z.save-load bs
  (sym (decode-encode (Word.Z.load bs)) ∙ cong (map-Maybe (fst coordinates)) h))

-- A proof about the existing [41,1,0] degree request and its complete
-- success response. Each arbitrary segment may come from a different
-- run. Their composite supplies the answer to the suspended resident.
module Itinerary (parts : List S.ΩS¹) where
  closed = Word.paste parts
  reached = invEq (V.represents S.base S.base) closed
  packet = Word.degree-request (map S.winding parts)

  private
    label : fst coordinates reached ≡ S.winding closed
    label = cong S.winding (secEq (V.represents S.base S.base) closed)

  bytes : Word.eval packet ≡ emit reached
  bytes = Word.run-degree (map S.winding parts)
    ∙ cong Word.ok (sym (Word.winding-path parts) ∙ sym label)

  installed : reopen (Word.eval packet) ≡ just reached
  installed = cong reopen bytes ∙ reopens reached

  returned : Word.eval packet ≡ Word.ok (Dial.observed closed)
  returned = bytes ∙ cong Word.ok (label ∙ sym (Dial.Dial.returns S.base closed))
