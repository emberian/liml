{-# OPTIONS --cubical --safe --guardedness #-}
module PortableClosureArchive where

open import Cubical.Foundations.Prelude renaming (I to Interval)
import ConversionFrameRequest
import RequestConversion
import ResidentLanguage

-- A closure presents a packet throughout conversion of its key. The
-- interpreter retains the payload at every cut, together with its origin.
module Protocol {ℓ} (K : Type ℓ) (F : K → Type ℓ) (gate : K → K → K) where
 module R = RequestConversion.At K F gate using (Payload; request-key)
 module P = ResidentLanguage.Machine.P K F gate using (Play)
 module At (x : K) (A : K → Type ℓ) (O : Type ℓ) (q : O → Interval → K)
   (packets : (o : O) (i : Interval) → R.Payload x A (q o i)) where
  Payload = R.Payload x A
  -- A receipt identifies the *entire denoted starting packet* with the
  -- packet at the current cut. Thus the snapshot retains the actual clock.
  Audit : (q : K) → Payload q → Type ℓ
  Audit k p = Σ[ o ∈ O ] Path (Σ K Payload) (q o i0 , packets o i0) (k , p)

  module C = ConversionFrameRequest.Requests.At K F gate x A Audit using (module Frame; module Return; module Retarget; destination; reply; callback; stamp; resumed; request-clock)
  module Frame = C.Frame using (Point; Trip; join; Paused)

  module Archive (o : O) where
    key-path : q o i0 ≡ q o i1
    key-path i = q o i
    dispatch = packets o
    at-cut : Interval → Frame.Point
    at-cut i = key-path i , dispatch i , o , (λ j → key-path (i ∧ j) , dispatch (i ∧ j))

    prefix : Frame.Trip (at-cut i0) (at-cut i1)
    prefix = key-path , (λ i → snd (at-cut i))

    module Resume {y} (p : key-path i1 ≡ y) where
      module Move = C.Retarget (at-cut i1) p using (arrived; trip; packet-line)
      whole : Frame.Trip (at-cut i0) Move.arrived
      whole = Frame.join prefix Move.trip

      parked : Frame.Paused (at-cut i1) whole
      parked = prefix , Move.trip , refl

      exact-clock : cong (R.request-key x) (C.resumed whole) ≡ key-path ∙ p
      exact-clock = C.request-clock whole

      old-origin : fst (C.stamp Move.arrived) ≡ o
      old-origin i = fst (transport-filler
        (λ j → Audit (p j) (Move.packet-line j)) (C.stamp (at-cut i1)) (~ i))

      -- The terminal play can be independently chosen by the receiving
      -- vat. Its reply and its proof re-enter the original callback along
      -- this saved route, including when the callback asks more questions.
      module Report {v} (policy : (a : Frame.Point) (r : C.reply a) → P.Play (C.callback a r) → Type v) where
        module H = C.Return policy using (Report; returning; compose)
        restore : H.Report Move.arrived → H.Report (at-cut i0)
        restore = H.returning whole

        in-stages : (r : H.Report Move.arrived) →
          restore r ≡ H.returning prefix (H.returning Move.trip r)
        in-stages = H.compose prefix Move.trip
