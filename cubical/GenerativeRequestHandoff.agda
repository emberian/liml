{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRequestHandoff where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Unit.Base using (Unit*; tt*; tt)
open import GenerativeHandoffScript public
import ResidentLanguage
import GenerativeHandoffResident
import GenerativeRequestArchive
import GenerativeHandoffResult

module Handoff {ℓ} (K : Type ℓ) (F : K → Type ℓ) where
  open GenerativeHandoffResident.Model K F using (Ticket; stable) public

  module B where
    module P = ResidentLanguage.Machine.P K F (λ _ q → q) using (ret; value)

  module Captured (x : K) (w : F x) where
    module A = GenerativeRequestArchive.Model.At K Ticket (λ k _ → F k) F stable Scope x F (λ k v → B.P.ret v)
      using (Origin; seal; module C; module SourceAt; module Archive)
    open GenerativeHandoffResident.Model.At K F x w using (origin) public
    module Act = GenerativeHandoffResident.Model.At.Code K F x w using (key-path; ρ)
    module Archive = A.Archive origin using (module Resume)

    open GenerativeHandoffResult.Handoff.Captured K F x w using (projection) public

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
