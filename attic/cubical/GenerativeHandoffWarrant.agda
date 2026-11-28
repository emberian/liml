{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeHandoffWarrant where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (lUnit)
import RequestConversion
import GenerativeRequestHandoff
import GenerativeHandoffPermit

module Model {ℓ} (K : Type ℓ) (F : K → Type ℓ) where
  module From (x : K) (sent : F x) where
    private
      module C = GenerativeRequestHandoff.Handoff.Captured K F x sent using (origin; projection; module A; module Reopen)
      module S₀ = C.A.SourceAt C.origin using (ρ; γ; key-path; grant; grant-line; grant-authored)
      module R = RequestConversion.At K F (λ _ q → q) using (request-key)
      module Seed = GenerativeHandoffPermit.Model.From K F x sent using (permit-value)

    abstract
      source-grant : S₀.grant ≡ sent
      source-grant = S₀.grant-authored ∙ Seed.permit-value

      normal-grant : S₀.grant-line i1 ≡ sent
      normal-grant = cong (λ p → subst F p S₀.grant) C.projection ∙ substRefl {B = F} {x = x} S₀.grant ∙ source-grant

    module Reopen {y : K} (p : x ≡ y) where
      private
        module A = C.A.Archive.Resume C.origin p using (whole; exact-clock; module Move)
        module M = A.Move using (arrived)

      observed : x ≡ y
      observed = cong (R.request-key x) (C.A.C.resumed A.whole)

      clock-β : observed ≡ p
      clock-β = A.exact-clock ∙ cong (_∙ p) C.projection ∙ sym (lUnit p)

      issued : F y
      issued = fst (fst (snd M.arrived))

      issued-β : issued ≡ subst F p sent
      issued-β = cong (subst F p) normal-grant
