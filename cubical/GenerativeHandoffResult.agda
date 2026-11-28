{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeHandoffResult where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import ClockedEcho
import GenerativeHandoffProjection
import GenerativeHandoffResident
import GenerativeHandoffScript as S
import GenerativeTopReply
import PureLambdaDenotation
import PureLambdaNormal as L

module Handoff {ℓ} (K : Type ℓ) (F : K → Type ℓ) where
  private module Co = GenerativeHandoffProjection.Model K (Unit* {ℓ}) using (atomic)
  private module D = PureLambdaDenotation.Model K (Unit* {ℓ}) using (extend)
  private module Tr = GenerativeTopReply.Model K F using (top)

  module Captured (x : K) (sent : F x) where
    private module Act = GenerativeHandoffResident.Model.At.Code K F x sent using (key-path; ρ; γ; loc; result; result-authored)

    abstract
      projection : Act.key-path ≡ refl
      projection = Co.atomic {Γ = S.Γ} {b = L.ticket} (L.vs L.vz) L.vz Act.ρ

      destination-projection : Act.loc tt* ≡ refl
      destination-projection = Co.atomic {Γ = S.Γ L.▻ L.ticket} {b = L.ticket}
        (L.vs (L.vs L.vz)) (L.vs L.vz) (D.extend Act.ρ tt*)

      -- The newest variable reads the independent warrant in this very run.
      source-returns-input : (v : F x) → Act.result i0 v ≡ v
      source-returns-input v = Act.result-authored tt* v ∙ Tr.top Act.γ v

      -- The callback rotates over both its input and its chosen destination.
      normal-returns-input : (v : F x) → Act.result i1 v ≡ v
      normal-returns-input = ClockedEcho.echo F Act.key-path (Act.loc tt*) (λ i → Act.result i)
        projection destination-projection source-returns-input
