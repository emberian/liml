{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRequestHandoff where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Unit.Base using (Unit*; tt*; tt)
open import GenerativeHandoffScript public
import ResidentLanguage
import GenerativeRequestArchive
import GenerativeHandoffProjection
import PureLambdaNormal as L

module Handoff {ℓ} (K : Type ℓ) (F : K → Type ℓ) where
  Ticket = Unit* {ℓ}
  stable : (k : K) → (Σ Ticket (λ _ → F k)) ≃ F k
  stable k = isoToEquiv (iso snd (λ w → tt* , w) (λ _ → refl) (λ { (lift tt , _) → refl }))

  module B where
    module P = ResidentLanguage.Machine.P K F (λ _ q → q) using (ret; value)
  module Co = GenerativeHandoffProjection.Model K Ticket

  module Captured (x : K) (w : F x) where
    module A = GenerativeRequestArchive.Model.At K Ticket (λ k _ → F k) F stable Scope x F (λ k v → B.P.ret v)
      using (Origin; seal; module C; module SourceAt; module Archive)
    origin : A.Origin
    origin = A.seal valid script ((tt* , x , tt*) , tt* , w)
    module Act = A.SourceAt origin using (key-path; ρ; γ; loc; result; result-authored)
    module Archive = A.Archive origin using (module Resume)

    abstract
      projection : Act.key-path ≡ refl
      projection = Co.projection (L.vs L.vz) L.vz Act.ρ

    -- The same archived closure can be delivered over two clock routes.
    -- Measure the independent reply from the returned run certificate.
    module Reopen {y : K} (clock : x ≡ y) where
      module Resume = Archive.Resume clock using (module Move; module Report)
      module Reports = Resume.Report (λ _ _ _ → Unit* {ℓ})
      remote : (v : F y) → Reports.H.Report Resume.Move.arrived
      remote v = v , tt* , tt*

      received : F y → F x
      received v = fst (Reports.restore (remote v))

      received-β : (v : F y) → received v ≡ subst F (sym clock) v
      received-β v = cong (λ path → subst F (sym path) v)
        (cong (_∙ clock) projection ∙ sym (lUnit clock))
