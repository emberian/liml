{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativePortObservation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Empty.Base using (⊥)
import GenerativeRequestHandoff
import GenerativeRequestEcho
import TwoPort as Ports
import TypedHandoff as H

module Replay (sent : Bool) (p : Ports.standard ≡ Ports.standard) where
  open GenerativeRequestHandoff.Handoff.Captured.Reopen Ports.TwoPort H.Address Ports.standard (lift sent) p
    using (received; received-β) public
  open GenerativeRequestEcho.Handoff.Captured.Reopen Ports.TwoPort H.Address Ports.standard (lift sent) p
    using (output; output-β) public

different-receipt : (sent reply : Bool) →
  Replay.received sent Ports.swap (lift reply) ≡
  Replay.received sent refl (lift reply) → ⊥
different-receipt sent reply h = H.route-observable sent reply
  (sym (cong lower (Replay.received-β sent Ports.swap (lift reply)))
    ∙ cong lower h ∙ cong lower (Replay.received-β sent refl (lift reply)))

different-result : (sent reply : Bool) →
  Replay.output sent Ports.swap (lift reply) ≡
  Replay.output sent refl (lift reply) → ⊥
different-result sent reply h = H.route-observable sent reply
  (sym (cong lower (Replay.output-β sent Ports.swap (lift reply))) ∙ cong lower h
    ∙ cong lower (Replay.output-β sent refl (lift reply)))
