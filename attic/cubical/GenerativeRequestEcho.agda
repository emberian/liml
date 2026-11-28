{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRequestEcho where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit.Base using (tt*)
import GenerativeRequestHandoff as Script
import GenerativeHandoffResult
import ResidentLanguage

module Handoff {ℓ} (K : Type ℓ) (F : K → Type ℓ) where
  private module P = ResidentLanguage.Machine.P K F (λ _ q → q) using (Program; value)
  module Captured (x : K) (sent : F x) where
    open GenerativeHandoffResult.Handoff.Captured K F x sent using (normal-returns-input)
    module Reopen {y : K} (clock : x ≡ y) where
      private module Closed = Script.Handoff.Captured.A.C K F x sent using (callback)
      private module Move = Script.Handoff.Captured.Reopen.Resume.Move K F x sent clock using (arrived)

      -- Execute the archived callback on the remote vat's chosen reply.
      -- Its normal result is measured after the original clock is restored.
      resident : F y → P.Program F x
      resident v = Closed.callback Move.arrived v

      output : F y → F x
      output v = P.value (resident v) tt*

      output-β : (v : F y) → output v ≡ subst F (sym clock) v
      output-β v = normal-returns-input (subst F (sym clock) v)
