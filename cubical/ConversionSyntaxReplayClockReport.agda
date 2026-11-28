{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxReplayClockReport where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit.Base using (Unit; tt*)
open import Cubical.Data.Int using (ℤ; _+_)
open import Cubical.Data.Sum.Base using (inl; inr)
import Cubical.HITs.S1.Base as Circle
import ConversionSyntaxReflected as C
import ConversionSyntaxReplayClock as Example
import ConversionSyntaxReplayScan

open Example using (module Clock; module Grown)
module S = ConversionSyntaxReplayScan.Source.Growth Unit (λ _ _ → Unit)
  Clock.Old (λ q → Circle.helix (Clock.reverse-clock q))

module Installed (seed n : ℤ) where
  module K = Example.Changed seed n
  open K using (module D)

  -- A fresh instrument reply is already visible in a single-step capture.
  -- The pending clock and editor do not need to have run.
  instrument-report : (v : ℤ) → S.scan 0 1 D.installed (inr v , tt*) ≡
    S.found 0 (S.event C.instrument Circle.base Circle.base (inl seed) (λ _ → Circle.base) v)
  instrument-report v = cong (λ w → S.found 0
    (S.event C.instrument Circle.base Circle.base w (λ _ → Circle.base) v)) (Grown.instrument-value (inl seed))

  -- Both the inherited prefix and its crossing can be recovered. The very
  -- next response reports its actual fresh editor ticket at offset two.
  before-editor : (v : ℤ) → S.scan 0 2 D.installed (inl v , tt* , tt*) ≡ S.clear
  before-editor v = refl

  editor-report : (v u : ℤ) → S.scan 0 3 D.installed (inl v , tt* , inr u , tt*) ≡
    S.found 2 (S.event C.editor Circle.base Circle.base (inl (v + n)) (λ _ → Circle.base) u)
  editor-report v u = cong (λ w → S.found 2
    (S.event C.editor Circle.base Circle.base w (λ _ → Circle.base) u))
    (D.handoff (inl v) ∙ Clock.old-winding n v)
