{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGuardedFamilyTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.List.Base using (List; [])
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as Fit
import GenerativeObservationSource as O
import GenerativeObservationDispatch as Run
import GenerativeObservationTransport as Transport
import GenerativeGuardedFamily as Source
import GenerativeGuardedFamilyModel as SourceModel

module Model {ℓ} (sig : Source.Signature) (K Ticket : Type ℓ) (Answers : K → Ticket → Type ℓ) where
  module R = SourceModel.Model sig K Ticket Answers using (module F; module D; module W; module M; module Base; module At; read-at)
  open R using (module F; module D; module W; module M; module Base; read-at)

  module At (provider : Base.Registry) where
    open R.At provider using (module Q; family; due)

    module Regraft {Γ Δ} {s : G.Tel Γ} {t : G.Tel Δ} (σ : L.Sub Γ Δ) (fit : Fit.SubFit s t σ)
      (δ : D.Env Δ) (ν : W.WEnv t δ) (γ : D.Env Γ) (η : W.WEnv s γ)
      (p : W.B.EnvLine (D.subEnv σ δ) γ) where
      module T = Transport.Model F.Method K Ticket Answers using (module At; module Binder)
      module S = F.Change {s = s} {t = t} σ fit using (operand; reindex; telescope)

      module Along (paid : T.Binder.sub-paid {s = s} {u = t} σ fit {δ} ν {γ} η p) where
        private
          leaf = T.At.operand {s = s} {t = t} σ fit δ ν γ η p paid
          module A = F.Action S.operand (read-at δ ν) (read-at γ η) leaf

        -- The clock can move the current read permission independently
        -- of the reindexing of the old operand. Observation coordinates
        -- carry an ordinary path, including nontrivial higher sorts.
        transport-family : ∀ {Ω} (f : F.Authored s Ω) {c c′ : K} → c ≡ c′ →
          {z z′ : Q.Values Ω} → z ≡ z′ →
          family (S.reindex f) δ ν c z ≡ family f γ η c′ z′
        transport-family f clock coords i = Q.Holds (A.family f i) (clock i) (coords i)

        transport-telescope : ∀ {Ω} (u : F.Telescope s Ω) {c c′ : K} → c ≡ c′ →
          {z z′ : Q.Values Ω} → z ≡ z′ →
          due (S.telescope u) δ ν c z ≡ due u γ η c′ z′
        transport-telescope u clock coords i = Q.Due (A.scope u i) (clock i) (coords i)
