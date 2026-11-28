{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxReplayReport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; idEquiv; invEq; isContr→Equiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Empty as Empty using (⊥*)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Unit using (Unit*; tt*; isContrUnit*)
import ConversionSyntaxReflected
import ConversionSyntaxRelation
import ReflectedParametricGrowth
import ConversionSyntaxReplayScan
import ConversionSyntaxReplayEligibility
import ConversionSyntaxReplayReportLocal

module Source {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  private module Src = ConversionSyntaxReflected.Source Atom Edge
  module Growth {m} (Old : Src.O.Ground m) (Fresh : Src.O.Ground.World Old → Type m) where
    private
      module Base = ReflectedParametricGrowth.Install.Growth Atom Edge Old Fresh
      module Left = Src.Run Old
      module Right = Src.Run Base.R
      module Rel = ConversionSyntaxRelation.Over.For Atom Edge Old Base.R Base.rel
    open Base.G using (World)
    module Read = ConversionSyntaxReplayScan.Source.Growth Atom Edge Old Fresh
    open Read public using (Event; event; Report; clear; found; Clear; scan)

    open ConversionSyntaxReplayReportLocal.Source.Growth Atom Edge Old Fresh public using (Eligible; local; accurate)

    module Runs {Γ x a} (c : Src.Code Γ x a) {γ δ} (e : Rel.K.envR Γ γ δ) where
      private
        grown = Right.run c δ
        comparison = Rel.fundamental c {γ} {δ} e
      module Audit = ConversionSyntaxReplayEligibility.Between.Audit Left.signature Right.signature Rel.bridge
        {A = λ w → Left.M.El a (γ , w)} {D = λ w → Right.M.El a (δ , w)} (Rel.Old.resultR a {γ} {δ} e) Eligible

      report : (n : ℕ) → Read.RC.Trace n grown → Report
      report n = scan zero n grown

      -- Clearing a scanned prefix is equivalent to producing its original
      -- receipt *and* comparison evidence at every operation that ran.
      exact : (n : ℕ) (β : Read.RC.Trace n grown) → Audit.Origins n comparison β ≃ Clear (report n β)
      exact n β = Audit.exact local n comparison β ∙ₑ accurate zero n grown β

      recover-prefix : (n : ℕ) (β : Read.RC.Trace n grown) →
        Clear (report n β) → Audit.Origins n comparison β
      recover-prefix n β = invEq (exact n β)
