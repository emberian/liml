{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSequenceBranchWords where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Maybe.Base using (just; nothing)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Unit.Base using (Unit)
open import Cubical.Relation.Nullary using (Dec)
import GenerativeSequenceEncoding as E
import GenerativeSequenceShipment as Ship
import GenerativeSequenceBranchImage as Branch
import GenerativeSequenceRouting as C
import GenerativeObservationRouting as R

names : E.Names R.Method
E.Names.label names R.read-bit = 0
E.Names.lookup names 0 = just R.read-bit
E.Names.lookup names (suc _) = nothing
E.Names.known names R.read-bit = refl

module Wire = Ship.Protocol names using (send; Accepted; accept; from-source; module Model)
private module M = Wire.Model.Installed Bool Unit (λ k _ → R.Answer k) R.table using (receive; sound)

-- A complete numeric image for the two-turn router. The first request
-- and both named-read arms refer to slots in the lexical scope. In the
-- last frame the selected address and its ticket occupy the newest pair.
words : List ℕ
words = 1 ∷ 2 ∷ 5 ∷ 24 ∷ 6 ∷ 23 ∷ 6 ∷
  4 ∷ 7 ∷ 6 ∷ 5 ∷ 25 ∷ 6 ∷ 21 ∷ 6 ∷
  3 ∷ 5 ∷ 23 ∷ 6 ∷ 22 ∷ 6 ∷
  3 ∷ 5 ∷ 25 ∷ 6 ∷ 24 ∷ 6 ∷
  0 ∷ 2 ∷ 5 ∷ 22 ∷ 6 ∷ 21 ∷ 6 ∷
  3 ∷ 5 ∷ 23 ∷ 6 ∷ 21 ∷ 6 ∷ []

written : Wire.send C.wire ≡ words
written = refl

check : Dec (Wire.Accepted R.cut words)
check = Wire.accept C.valid words

known : Wire.Accepted R.cut words
known = Wire.from-source C.valid C.source

module Vat (ok : Wire.Accepted R.cut words) where
  resident = M.receive ok (R.ρ , R.origin) false
  open Branch.Replayed resident (M.sound C.valid C.source ok (R.ρ , R.origin) false)
    public using (parked; residual; same-stop; two; one; distinct)
