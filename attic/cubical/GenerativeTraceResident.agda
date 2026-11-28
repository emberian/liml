{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeTraceResident where

open import Cubical.Foundations.Prelude renaming (I to Interval)
open import Cubical.Foundations.Path using (compPathl-cancel)
open import Cubical.Foundations.Equiv using (_≃_; invEq)
open import Cubical.Foundations.Transport using (transport⁻-fillerExt)
open import Cubical.Data.List.Base using (List)
import GenerativeWireImage as Image
import GenerativeAnnotatedScope as Scope
import GenerativeKeyTrace as Trace
import GenerativeKeyTraceCoherence
import GenerativeCheckpointWarrants
import GenerativeRequestSource as Request
import PortableClosureArchive
import RequestConversion
import ResidentLanguage

-- Running a saved history yields an actual request packet. Its callback can
-- call another vat and can inspect both its incoming and outgoing evidence.
module Model {ℓ} (Key Ticket : Type ℓ) (E : Key → Ticket → Type ℓ)
  (F : Key → Type ℓ) (receipt : (k : Key) → Σ Ticket (E k) ≃ F k) where
  module Source = GenerativeCheckpointWarrants.Model Key Ticket E
  module W = Source.W
  module D = Source.D
  module Program = ResidentLanguage.Machine.P Key F (λ _ q → q)
  module Call = RequestConversion.At Key F (λ _ q → q)
  private module Higher = GenerativeKeyTraceCoherence.Model Key Ticket E

  -- A history is an addressed word sequence together with evidence that the
  -- sequence replays from this exact origin. Only such a value can enter a
  -- receiving continuation.
  History : ∀ {im} → Image.Origin im → Type ℓ
  History o = Lift {j = ℓ} (Σ (List Trace.Stop) (Trace.Trail o))

  module ByHistory {im} (o : Image.Origin im) (ρ : D.Env (Image.Image.spine im))
    (η : W.WEnv (Scope.scope (Image.Origin.scope o)) ρ)
    (x : Key) (A : Key → Type ℓ) (continue : History o → (k : Key) → F k → Program.Program A k) where

    Origin = History o
    Payload = Call.Payload x A

    module Packet (h : Origin) where
      trace = snd (lower h)
      private
        module Closed = Trace.Closed o trace
        module M = Higher.Closed o trace ρ η
        module Old = Request.Request Closed.original
        module Now = Request.Request Closed.source
      route = M.key-line
      dest : Ticket → Key
      dest a = D.eval Old.destination (D.extend ρ a)

      private
        output : Ticket → Ticket
        output a = D.eval Old.callback (D.extend ρ a)
        initial : (a : Ticket) → E (route i0) a → E (dest a) (output a)
        initial a old = W.evalW Old.callback-typed (D.extend ρ a)
          (W.extendW {s = Closed.T} {A = _} {ρ = ρ} {x = a} η old)
        current : (a : Ticket) → E (route i1) a → E (dest a) (output a)
        current a new = W.evalW Now.callback-typed (D.extend ρ a)
          (W.extendW {s = Closed.T} {A = _} {ρ = ρ} {x = a} η new)
        before : (i : Interval) (a : Ticket) → E (route i) a → E (route i0) a
        before i a = transport⁻-fillerExt (λ j → E (route j) a) i

        extract : (i : Interval) → F (route i) → Σ Ticket (E (route i))
        extract i = invEq (receipt (route i))
        grant : (i : Interval) → F (route i)
        grant i = fst (receipt (route i)) (D.eval Old.permit ρ , M.sent i)
        stop : (i : Interval) → F (route i) → Key
        stop i r = dest (fst (extract i r))
        next : (a : Ticket) → E (dest a) (output a) → Program.Program A (dest a)
        next a w = continue h (dest a) (fst (receipt (dest a)) (output a , w))

      -- The callback's actual output receipt, indexed at its new destination.
      paid : (r : F (route i1)) → F (stop i1 r)
      paid r = let a , w = extract i1 r in fst (receipt (dest a)) (output a , current a w)

      start : Payload (route i0)
      start = grant i0 , stop i0 , λ r → let a , w = extract i0 r in next a (initial a w)
      finish : Payload (route i1)
      finish = grant i1 , stop i1 , λ r → let a , w = extract i1 r in next a (current a w)

      private
        travel : (i : Interval) → Payload (route i)
        travel i = grant i , stop i , λ r → let a , w = extract i r in next a (initial a (before i a w))

        agrees : (a : Ticket) (w : E (route i1) a) → initial a (before i1 a w) ≡ current a w
        agrees a w = M.Return.output a (before i1 a w) w
          (symP (transport-filler (λ i → E (route (~ i)) a) w))

        end : travel i1 ≡ finish
        end i = grant i1 , stop i1 , λ r → let a , w = extract i1 r in next a (agrees a w i)

      dispatched : PathP (λ i → Payload (route i)) start finish
      dispatched = subst (PathP (λ i → Payload (route i)) start) end (λ i → travel i)

    module Machine = PortableClosureArchive.Protocol.At Key F (λ _ q → q) x A Origin
      (λ h i → Packet.route h i) (λ h i → Packet.dispatched h i)

    module Reopen (h : Origin) {y : Key} (p : Packet.route h i1 ≡ y) where
      private module Trip = Machine.Archive.Resume h p
      restored = Machine.C.resumed Trip.whole
      seen = cong (Call.request-key x) restored
      clock : seen ≡ Packet.route h ∙ p
      clock = Trip.exact-clock
      external : sym (Packet.route h) ∙ seen ≡ p
      external = cong (sym (Packet.route h) ∙_) clock ∙ compPathl-cancel (sym (Packet.route h)) p
      history : fst (Machine.C.stamp Trip.Move.arrived) ≡ h
      history = Trip.old-origin

      -- A report contains the independently supplied far reply, an actual
      -- play of the selected continuation, and the policy on that play.
      module Report {v} (policy : (a : Machine.Frame.Point) (r : Machine.C.reply a) →
        Program.Play (Machine.C.callback a r) → Type v) where
        open Trip.Report policy public using (module H; restore; in-stages)

  module Run {im} (o : Image.Origin im) (ρ : D.Env (Image.Image.spine im))
    (η : W.WEnv (Scope.scope (Image.Origin.scope o)) ρ)
    (x : Key) (A : Key → Type ℓ) (continue : (k : Key) → F k → Program.Program A k) where
    open ByHistory o ρ η x A (λ _ → continue) public
