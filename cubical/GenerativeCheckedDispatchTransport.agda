{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeCheckedDispatchTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
import GenerativePaidConversion
import GenerativeRequestAlignment
import GenerativeRequestArchiveAlignment
import GenerativeObservationAlignment

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module C = GenerativePaidConversion.Model K T Answers using (agreement)

  module Requests (F : K → Type ℓ) (receipt : (k : K) → (Σ T (Answers k)) ≃ F k) where
    module Edit = GenerativeRequestAlignment.Model.Run K T Answers F receipt C.agreement
      using (key-path; permit-path; address; token; grant; callback; dispatch)
    module Open = GenerativeRequestArchiveAlignment.Model.Archive K T Answers F receipt C.agreement
      using (opened; reopened; resume)

  module Inspect (Addr : Type) where
    module Edit = GenerativeObservationAlignment.Model.Edits Addr K T Answers C.agreement using (module Installed)

