{-# OPTIONS --cubical --safe --guardedness #-}
module ResidentCustodyClock where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; invEq; secEq; _∙ₑ_)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Int using (ℤ; pos; 0≢1-ℤ)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Empty.Base using (⊥)
import Cubical.HITs.S1.Base as Clock
import ResidentProtocol as RP
import ResidentCustody as C
import ResidentCustodyFork as F
import InteractionSignedWords as Signed
import OpenImageWire as Wire

-- One public event, "open", reveals neither its granting clock nor any
-- choice of coordinates. The next command, "sample", charges a ticket
-- in the integer cover at the actual clock opened by the previous grant.
interface : RP.Signature ℓ-zero ℓ-zero ℓ-zero
RP.Signature.World interface = Unit
RP.Signature.Command interface _ = Bool
RP.Signature.Answer interface _ _ = Unit
RP.Signature.next interface _ _ _ = tt

policy : C.Policy interface
C.Policy.State policy _ = Clock.S¹
C.Policy.Grant policy d false tt = Clock.S¹
C.Policy.Grant policy d true tt = Clock.helix d
C.Policy.spend policy d false tt e = e
C.Policy.spend policy d true tt e = d

module W = C.Under policy
method : W.P.Program (λ _ → Unit) tt
method = W.P.call false (λ _ → W.P.ret tt)
caller : (w : Unit) → Unit → W.P.Program (λ _ → Unit) w
caller w _ = W.P.call true (λ _ → W.P.ret tt)

-- Both clients are photographed after open and finish sample with the
-- number zero. Even these *fixed, already licensed* runs have an entire
-- integer's worth of ways to prove their shared issuing origin.
module B = F.Calls policy method Clock.base 1 (tt , tt*) caller caller
home : B.Grants
home = Clock.base , tt*
zero-future : B.L home
zero-future = (tt , pos 0) , tt*
view : B.M.Independent
view = (home , zero-future) , home , zero-future
abstract
  issued : B.Issued
  issued = invEq B.decode view

  pinned : fst B.decode issued ≡ view
  pinned = secEq B.decode view

grant-clock : B.Grants ≃ Clock.S¹
grant-clock = isoToEquiv (iso fst (_, tt*) (λ _ → refl) (λ _ → refl))

Endpoints : B.M.Independent → Type
Endpoints b = fst (fst b) ≡ fst (snd b)

abstract
  projected : fiber B.fork issued ≃ Clock.ΩS¹
  projected = B.merge issued ∙ₑ pathToEquiv (cong Endpoints pinned)
    ∙ₑ congEquiv grant-clock

repairs : fiber B.fork issued ≃ ℤ
repairs = projected ∙ₑ isoToEquiv Clock.ΩS¹Isoℤ

-- Choose a reconciliation before converting a zero-ticket between the
-- peers' coordinates. Its effect is observable even with fixed endpoints.
ticket : fiber B.fork issued → ℤ
ticket r = subst Clock.helix (fst projected r) (pos 0)

paid : (i : ℤ) → ticket (invEq repairs i) ≡ i
paid i = secEq repairs i

incompatible : ticket (invEq repairs (pos 0)) ≡ ticket (invEq repairs (pos 1)) → ⊥
incompatible h = 0≢1-ℤ (sym (paid (pos 0)) ∙ h ∙ paid (pos 1))

-- The complete merge witness (up to its paths) has a canonical signed
-- representation even though no such word codec exists for a circle point.
module Packet = Wire.Closed Signed.integer
encode : fiber B.fork issued → Wire.Words
encode r = Packet.save (ticket r)

open import Cubical.Data.Maybe.Base using (Maybe; just; map-Maybe)
restore : Wire.Words → Maybe (fiber B.fork issued)
restore bs = map-Maybe (invEq repairs) (Packet.load bs)
roundtrip : (r : fiber B.fork issued) → restore (encode r) ≡ just r
roundtrip r = cong (map-Maybe (invEq repairs)) (Packet.load-save (ticket r))
  ∙ cong just (retEq repairs r)
  where open import Cubical.Foundations.Equiv using (retEq)
