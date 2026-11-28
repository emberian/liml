{-# OPTIONS --cubical --safe --guardedness #-}
module NativeReplyWindingDecoder where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int using (ℤ; pos; negsuc)
open import Cubical.Data.List.Base using ([]; _∷_; _++_)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing; map-Maybe)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (tt*)
open import ReplyUniverse
open import ReplyUniverseTyping using (Formed; returnT; readT; splitT; indexed; number; literal; fetch; here; there)
import ReplyUniverseProtocol as Num
import NativeReplyWinding as Source
import ReplyUniverseCodec as Wire
import InteractionMachine as I
open import Cubical.HITs.S1.Base using (S¹)

-- Existing opcode 32. Sign zero denotes pos n. Sign one denotes negsuc n
-- (integer −(n+1)), so both components are ordinary unsigned fields.
dependent : ℕ → ℕ → Ty
dependent root index = RGround (lit root) (var index)

arm : ℕ → Program
arm root = read (dependent root 0) (yield (dependent root 1) (var 0))

receiver : Program
receiver = read RNat (read RNat (branch (var 1) (lit 0) (arm 13) (arm 14)))

formed : ∀ {Γ} → Formed Γ receiver
formed = readT number (readT number (splitT (fetch (there here)) literal
  (readT (indexed literal (fetch here))
    (returnT (indexed literal (fetch (there here))) (fetch here)))
  (readT (indexed literal (fetch here))
    (returnT (indexed literal (fetch (there here))) (fetch here)))))

-- The HOL decoder proves the same table of opcode-32 source words.
source-words : Words
source-words = 7 ∷ 8 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 1 ∷ 7 ∷ 0 ∷ 0 ∷ 6 ∷ 1 ∷ 1 ∷ 13 ∷ 0 ∷ 0 ∷ 7 ∷
  8 ∷ 0 ∷ 1 ∷ 14 ∷ 0 ∷ 1 ∷ 7 ∷ 0 ∷ 0 ∷ 6 ∷ 1 ∷ 1 ∷ 14 ∷ 0 ∷ 0 ∷ 7 ∷
  5 ∷ 2 ∷ 0 ∷ 1 ∷ 1 ∷ 0 ∷ 2 ∷ 1 ∷ 6 ∷ 2 ∷ 1 ∷ 6 ∷ []

encoded : Wire.encode receiver [] ≡ source-words
encoded = refl

decoded : Wire.parse source-words ≡ just (receiver , [])
decoded = refl

header : ℤ → Words
header (pos n) = 0 ∷ n ∷ []
header (negsuc n) = 1 ∷ n ∷ []

-- This is the request the numeric schema announces after the two new
-- fields. Return and structural rejection have no outstanding address.
next-field : Program → Words → Words → Maybe Addr
next-field p vs xs with walk p vs xs
... | nothing = nothing
... | just (q , γ) = on-head nothing (λ a _ → just (address a γ)) (peek q γ)

announces : ∀ z vs → next-field receiver vs (header z) ≡ just (address (Source.address-of z) vs)
announces (pos n) vs = refl
announces (negsuc n) vs = refl

confirms : ∀ z vs v → Num.finish receiver vs (header z ++ (v ∷ []))
  ≡ just (address (Source.address-of z) vs , v)
confirms (pos n) vs v = refl
confirms (negsuc n) vs v = refl

-- The mounted source uses a literal address; the byte program computes it
-- using a locally bound field. Compare both at their actual register rows.
public-address : (t : S¹) → Words → Source.E.M.Op t → Maybe Addr
public-address t ws (Source.E.M.supply A) = just (address A ws)
public-address t ws _ = nothing

mounted-request : (h : Source.R.History) → Maybe Addr
mounted-request (t , ρ) = public-address t (Source.Dispatch.Cut.cut t (Source.Dispatch.capture t ρ))
  (I.offer (Source.Dispatch.Cut.resume t (Source.Dispatch.capture t ρ)))

private
  literal-in : ∀ z vs γ → address (Source.address-of z) vs ≡ address (Source.address-of z) γ
  literal-in (pos n) vs γ = refl
  literal-in (negsuc n) vs γ = refl

restores : (h : Source.R.History) (vs : Words) →
  next-field receiver vs (header (Source.measure h)) ≡ mounted-request h
restores h@(t , ρ) vs = announces (Source.measure h) vs
  ∙ cong just (literal-in (Source.measure h) vs row)
  ∙ cong (public-address t row) (sym (Source.Dispatch.opening t ρ))
  where row = Source.Dispatch.Cut.cut t (Source.Dispatch.capture t ρ)

-- The complete set of actual accepted replies at the mounted source
-- carries its own original proof. A fresh receiver with a different grant
-- needs to supply that evidence according to its own admission policy.
module Replies (h : Source.R.History) (vs : Words) where
  t = fst h
  ρ = snd h
  row = Source.Dispatch.Cut.cut t (Source.Dispatch.capture t ρ)
  resumed = Source.Dispatch.Cut.resume t (Source.Dispatch.capture t ρ)
  input = Source.E.M.P.Answer t row (I.offer resumed)

  moved : input ≡ Source.E.C.Entry t (address (Source.address-of (Source.measure h)) vs)
  moved = cong (Source.E.M.P.Answer t row) (Source.Dispatch.opening t ρ)
    ∙ cong (Source.E.C.Entry t) (literal-in (Source.measure h) row vs)

-- At the *actual* word stack of this completed resident, one old origin
-- suffices to run any subsequent ordinary opcode-32 source. Its choices
-- of numeric fields are preserved. The enriched observer above can still
-- distinguish what happened between the two original origins.
module After (h : Source.R.History) where
  open import Cubical.Foundations.Equiv using (fiber)
  import Cubical.HITs.S1.Base as Circle
  import ReplyUniverseProjection as Projection
  import ReplyUniverseTyping as T
  import NativeReplyFuture as Future

  t = fst h
  ρ = snd h
  row = Source.E.M.P.end t (Source.E.machine t) ρ

  retained : Circle.base ≡ t
  retained = let n , first , last = Source.E.inputs t ρ in snd (snd first)

  module F = Future.At Circle.S¹ Circle.base t (Projection.Allowed Source.table)

  module Continue {Γ p} (d : Formed Γ p) (rich : F.A.Old.F.C.Env Γ (registers row))
      (bare : F.A.New.F.C.Env Γ (registers row)) where
    module C = F.Continue d row rich bare

    replay : (b : C.Bare) → fiber C.forget b
    replay = C.replay retained

    exact-inputs : (b : C.Bare) → C.rich-fields (fst (replay b)) ≡ C.native-fields b
    exact-inputs = C.replayed-words retained

-- A proposed checkpoint format can reproduce every source offer on this
-- fiber exactly when it can recover the relative integer on that fiber.
-- The summary is arbitrary and can hold additional private information.
module Summary {ℓ} (Q : Type ℓ) (send : Source.Fixed → Q) where
  Offsets = Σ[ readout ∈ (Q → ℤ) ]
    ((x : Source.Fixed) → readout (send x) ≡ Source.measure (fst x))

  Offers = Σ[ ask ∈ (Q → Maybe Addr) ]
    ((x : Source.Fixed) → ask (send x) ≡ mounted-request (fst x))

  read-address : Maybe Addr → ℤ
  read-address (just (ground 13 n)) = pos n
  read-address (just (ground 14 n)) = negsuc n
  read-address _ = pos 0

  read-header : ∀ z → read-address (next-field receiver [] (header z)) ≡ z
  read-header (pos n) = refl
  read-header (negsuc n) = refl

  from-offset : Offsets → Offers
  from-offset (readout , correct) = (λ q → next-field receiver [] (header (readout q))) ,
    λ x → cong (λ z → next-field receiver [] (header z)) (correct x) ∙ restores (fst x) []

  to-offset : Offers → Offsets
  to-offset (ask , correct) = (λ q → read-address (ask q)) ,
    λ x → cong read-address (correct x ∙ sym (restores (fst x) []))
      ∙ read-header (Source.measure (fst x))

  witness : ℤ → Source.Fixed
  witness z = Source.run z , Source.packet-constant z

  separates : Offers → (j k : ℤ) → send (witness j) ≡ send (witness k) → j ≡ k
  separates d j k same = sym (Source.reads j) ∙ sym (snd (to-offset d) (witness j))
    ∙ cong (fst (to-offset d)) same ∙ snd (to-offset d) (witness k) ∙ Source.reads k
