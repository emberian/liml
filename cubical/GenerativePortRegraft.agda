{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativePortRegraft where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool)
import GenerativeRequestEcho
import PortCallbackRegraft
import ResidentLanguage
import TypedHandoff as H
import TwoPort as Ports

private
  x = Ports.standard
  module P = ResidentLanguage.Machine.P Ports.TwoPort H.Address (λ _ q → q) using (Program; ret)

-- The old branches are precisely those under the stationary reopening of
-- this generated source. The edit identifies its two possible remote replies.
module Restore (sent : Bool) where
  private
    module R = GenerativeRequestEcho.Handoff.Captured.Reopen Ports.TwoPort H.Address x (lift sent) refl using (resident; output-β)
    echo : (v : H.Address x) → R.resident v ≡ P.ret v
    echo v = cong (λ t → P.ret {A = H.Address} {x = x} t) (R.output-β v ∙ substRefl {B = H.Address} {x = x} v)

  open PortCallbackRegraft.Echo R.resident echo using (module Granted; rotating-image; fixed-clock-impossible) public
