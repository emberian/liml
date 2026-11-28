{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeNativeHandoffClock where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Empty.Base using (⊥)
import ConversionFrameFlight as Clock
import ConversionFrameFlightAdmission as Native
import GenerativeHandoffWarrant
import GenerativeRequestEcho
import GenerativeRequestHandoff
import OpenImageSyntax as Wire
import TicketCompilation as T
import TwoPort as Port

-- Every wire natural decodes to a ticket. Its low bit lives at the
-- current cut, while its high payload is constant along the clock.
open Native using (move; move-pack) public

decode : ℕ → T.Ticket Port.standard
decode n = lift (Native.decode n)

private
  moved : (w : Clock.Word) (a : ℕ) →
    T.pack (fst (Native.decode a)) (Clock.port (snd (Native.decode a)) w) ≡ move w a
  moved w a = sym (move-pack w (fst (Native.decode a)) (snd (Native.decode a))) ∙ cong (move w) (Native.pack-decode a)

  x = Port.standard
  forward : (w : Clock.Word) (a : ℕ) → T.encode (subst T.Ticket (Clock.physical w) (decode a)) ≡ move w a
  forward w a = cong T.encode (T.carry (Clock.physical w) n b) ∙ cong (T.pack n) (Clock.action w b) ∙ moved w a
    where
    n = fst (Native.decode a)
    b = snd (Native.decode a)

  backward : (w : Clock.Word) (a : ℕ) → T.encode (subst T.Ticket (sym (Clock.physical w)) (decode a)) ≡ move w a
  backward w a = cong T.encode (T.carry (sym (Clock.physical w)) n b) ∙ cong (T.pack n) (Clock.incoming w b) ∙ moved w a
    where
    n = fst (Native.decode a)
    b = snd (Native.decode a)

-- This closure's key is fst (x , witness), its permit is snd of that
-- dependent pair, and its callback returns the newly bound reply.
module Run (route : Clock.Word) (sent : ℕ) where
  private
    p = Clock.physical route
    module Send = GenerativeHandoffWarrant.Model.From.Reopen Port.TwoPort T.Ticket x (decode sent) p using (issued; issued-β; observed; clock-β)
    module Return = GenerativeRequestHandoff.Handoff.Captured.Reopen Port.TwoPort T.Ticket x (decode sent) p using (received; received-β)
    module Eval = GenerativeRequestEcho.Handoff.Captured.Reopen Port.TwoPort T.Ticket x (decode sent) p using (output; output-β)

  clock : x ≡ x
  clock = Send.observed

  clock-law : clock ≡ Clock.physical route
  clock-law = Send.clock-β

  pushed : ℕ
  pushed = T.encode Send.issued

  pulled output : ℕ → ℕ
  pulled a = T.encode (Return.received (decode a))
  output a = T.encode (Eval.output (decode a))

  pushed-law : pushed ≡ move route sent
  pushed-law = cong T.encode Send.issued-β ∙ forward route sent

  pulled-law : (a : ℕ) → pulled a ≡ move route a
  pulled-law a = cong T.encode (Return.received-β (decode a)) ∙ backward route a

  output-law : (a : ℕ) → output a ≡ move route a
  output-law a = cong T.encode (Eval.output-β (decode a)) ∙ backward route a

  -- The clock stamp contains the full word, even on the stationary
  -- and even-parity branches. The key identifier is a wire parameter
  -- naming the single captured key binder in this authored request.
  stamp : Bool → ℕ → List ℕ
  stamp home key = Wire.bit (Clock.port home route) ∷ Clock.code route ∷ key ∷ pushed ∷ []

  stamp-law : (home : Bool) (key : ℕ) → stamp home key ≡
    Wire.bit (Clock.port home route) ∷ Clock.code route ∷ key ∷ move route sent ∷ []
  stamp-law home key i = Wire.bit (Clock.port home route) ∷ Clock.code route ∷ key ∷ pushed-law i ∷ []

  delivery : ℕ → ℕ → List ℕ
  delivery key a = 3 ∷ key ∷ key ∷ T.encode (decode a) ∷ pulled a ∷ output a ∷ Clock.code route ∷ []

  delivery-law : (key a : ℕ) → delivery key a ≡
    3 ∷ key ∷ key ∷ a ∷ move route a ∷ move route a ∷ Clock.code route ∷ []
  delivery-law key a i = 3 ∷ key ∷ key ∷ Native.pack-decode a i ∷ pulled-law a i ∷ output-law a i ∷ Clock.code route ∷ []

  -- gf_paid scans the original telescope again on delivery. Here the
  -- telescope has one name and one paid ticket. The arriving reply and
  -- the destination selected by the callback add three more checks.
  module Cut (home : Bool) (key : ℕ) where
    private
      src = Wire.bit home
      dst = Wire.bit (Clock.port home route)
      issue : (w pushed : ℕ) → List Clock.Fact
      issue w pushed = (src , key , w) ∷ (dst , key , pushed) ∷ []
      answer : (fresh back out : ℕ) → List Clock.Fact
      answer fresh back out = (dst , key , fresh) ∷ (src , key , back) ∷ (src , key , out) ∷ []

    offer-facts : List Clock.Fact
    offer-facts = issue (T.encode (decode sent)) pushed

    offer-facts-law : offer-facts ≡ issue sent (move route sent)
    offer-facts-law i = issue (Native.pack-decode sent i) (pushed-law i)

    now-facts : ℕ → List Clock.Fact
    now-facts a = offer-facts ++ answer (T.encode (decode a)) (pulled a) (output a)

    native-facts : ℕ → List Clock.Fact
    native-facts a = issue sent (move route sent) ++ answer a (move route a) (move route a)

    facts-law : (a : ℕ) → now-facts a ≡ native-facts a
    facts-law a i = offer-facts-law i ++ answer (Native.pack-decode a i) (pulled-law a i) (output-law a i)

    paid : ∀ {ℓ} (E : Clock.Fact → Type ℓ) (a : ℕ) → Native.All E (now-facts a) ≃ Native.All E (native-facts a)
    paid E a = pathToEquiv (cong (Native.All E) (facts-law a))

    -- Revoking ANY obligation at the new cut suffices, even following a
    -- valid historical offer. E can retain the actual evidence at each
    -- occurrence, including the two checks that coincide for this echo.
    revoked : ∀ {o n} (old : Clock.Fact → Type o) (now : Clock.Fact → Type n) (a : ℕ) →
      Native.All old offer-facts → (Native.All now (native-facts a) → ⊥) → Native.All now (now-facts a) → ⊥
    revoked old now a _ missing proof = missing (fst (paid now a) proof)
