{-# OPTIONS --cubical --safe --guardedness #-}
module ClockProofWireMachine where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; false; true; _≟_)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; _·_)
open import Cubical.Data.Int.Properties using (discreteℤ)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import Cubical.Data.Maybe.Properties using (just-inj; ¬nothing≡just)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Nat.Properties using (znots)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary.Base using (Dec; yes; no)
import Cubical.Data.Empty.Base as Empty
import ClockProofTransformer as P
import ClockProofWire as Wire
open import OpenImageWire as W using (Words; Codec)
open import RequestClockSheetGrowth using (odd)

Operand = P.Program × ℤ
private
  Args : Bool → Type
  Args false = Operand
  Args true = Operand × Operand

  argv = W.pair Wire.framed Wire.signed

  fields : (b : Bool) → Codec (Args b)
  fields false = argv
  fields true = W.pair argv argv

Command = Σ Bool Args

data Packet : Type where
  hello : Packet
  call : Command → Packet

run-packet : P.Program → ℤ → Packet
run-packet f n = call (false , f , n)

compare-packet : P.Program → ℤ → P.Program → ℤ → Packet
compare-packet f m g n = call (true , (f , m) , (g , n))

private
  module Body = W.Closed (W.dependent W.mark fields)

encode : Packet → Words
encode hello = 0 ∷ []
encode (call c) = Body.save c

private
  fallback : Words → Maybe Packet
  fallback (0 ∷ []) = just hello
  fallback _ = nothing

  select : Words → Maybe Command → Maybe Packet
  select w nothing = fallback w
  select w (just c) = just (call c)

decode : Words → Maybe Packet
decode w = select w (Body.load w)

decode-encode : ∀ p → decode (encode p) ≡ just p
decode-encode hello = refl
decode-encode (call c) = cong (select (Body.save c)) (Body.load-save c)

private
  from-hello : ∀ w {p} → fallback w ≡ just p → encode p ≡ w
  from-hello [] bad = Empty.rec (¬nothing≡just bad)
  from-hello (0 ∷ []) h = cong encode (sym (just-inj _ _ h))
  from-hello (0 ∷ _ ∷ _) bad = Empty.rec (¬nothing≡just bad)
  from-hello (suc _ ∷ _) bad = Empty.rec (¬nothing≡just bad)

  from-call : ∀ w obj {p} → Body.load w ≡ obj → select w obj ≡ just p → encode p ≡ w
  from-call w nothing e h = from-hello w h
  from-call w (just c) e h = cong encode (sym (just-inj _ _ h)) ∙ Body.save-load w e

encode-decode : ∀ w {p} → decode w ≡ just p → encode p ≡ w
encode-decode w = from-call w (Body.load w) refl

-- Each bit decides inhabitation; the semantic interfaces which consume
-- these bits still return geometric evidence at the actual receiving cut.
bit : ∀ {ℓ} {A : Type ℓ} → Dec A → ℕ
bit (yes _) = 1
bit (no _) = 0

satisfied : ∀ {ℓ} {A : Type ℓ} (d : Dec A) → bit d ≡ 1 → A
satisfied (yes a) _ = a
satisfied (no _) bad = Empty.rec (znots bad)

confirms : ∀ {ℓ} {A : Type ℓ} (d : Dec A) → A → bit d ≡ 1
confirms (yes _) _ = refl
confirms (no reject) a = Empty.rec (reject a)

output : P.Program → ℤ → ℤ
output f n = P.score f · n

whole-bit projected-bit : ℤ → ℤ → ℕ
whole-bit m n = bit (discreteℤ m n)
projected-bit m n = bit (odd m ≟ odd n)

run-response : P.Program → ℤ → Words
run-response f n = 1 ∷ Wire.zig (P.score f) ∷ Wire.zig (output f n) ∷ []

compare-response : ℤ → ℤ → Words
compare-response m n = 2 ∷ Wire.zig m ∷ Wire.zig n ∷ whole-bit m n ∷ projected-bit m n ∷ []

respond : Packet → Words
respond hello = 42 ∷ 1 ∷ []
respond (call (false , f , n)) = run-response f n
respond (call (true , (f , m) , (g , n))) = compare-response (output f m) (output g n)

private
  send : Maybe Packet → Words
  send nothing = 0 ∷ []
  send (just p) = respond p

machine : Words → Words
machine w = send (decode w)

accepts : (p : Packet) → machine (encode p) ≡ respond p
accepts p = cong send (decode-encode p)

refuses : ∀ w → decode w ≡ nothing → machine w ≡ 0 ∷ []
refuses w = cong send

-- Every response to a successfully decoded packet can be read off the
-- canonical words for precisely that packet, including the reserved hello.
received : ∀ w {p} → decode w ≡ just p → (encode p ≡ w) × (machine w ≡ respond p)
received w h = encode-decode w h , cong send h

same-receipt-request negative-request : Words
same-receipt-request = encode (compare-packet P.stay (pos 1) (P.then P.incoming P.incoming) (pos 1))
negative-request = encode (run-packet (P.reverse (P.then P.incoming P.incoming)) (negsuc 2))

same-receipt-response : machine same-receipt-request ≡ 2 ∷ 0 ∷ 4 ∷ 0 ∷ 1 ∷ []
same-receipt-response = refl

negative-response : machine negative-request ≡ 1 ∷ 3 ∷ 12 ∷ []
negative-response = refl
