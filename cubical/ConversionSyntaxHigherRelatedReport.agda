{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherRelatedReport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_)
open import Cubical.Data.Nat.Base using (ℕ)
import ConversionSyntaxReflected
import ConversionSyntaxRelation
import ConversionSyntaxReplayReportLocal as Reports
import ConversionSyntaxReplayEligibility as Eligibility
import ReflectedParametricGrowth
import RelationalPlay
import HandlerFrontier

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  private module Src = ConversionSyntaxReflected.Source Atom Edge
  module Growth {m} (G : Src.O.Ground m) (Fresh : Src.O.Ground.World G → Type m) where
    private
      module Ext = ReflectedParametricGrowth.Install.Growth Atom Edge G Fresh using (R; rel)
      module Left = Src.Run G using (signature)
      module Right = Src.Run Ext.R using (signature)
      module C = ConversionSyntaxRelation.Over.For Atom Edge G Ext.R Ext.rel using (bridge)
    module Read = Reports.Source.Growth Atom Edge G Fresh using (Eligible; local; accurate; Clear; scan)
    module Cut = HandlerFrontier.Checkpoints Right.signature using (Trace)
    module At {a b z} (A : Src.O.Ground.World G → Type a) (B : Src.O.Ground.World G → Type b)
      (V : ∀ {u v} → u ≡ v → A u → B v → Type z) where
      module W = RelationalPlay.Between.Lifted Left.signature Right.signature C.bridge {A = A} {D = B} V using (ProgramR)
      module Audit = Eligibility.Between.Audit Left.signature Right.signature C.bridge
        {A = A} {D = B} V Read.Eligible using (Origins; exact)
      -- The scanner reads only the receiving prefix. A clear report
      -- reconstructs the old replies and their witness at each operation.
      scan-exact : ∀ {u v s p q} (d : W.ProgramR {u} {v} s p q) (j n : ℕ) (β : Cut.Trace n q) →
        Audit.Origins n d β ≃ Read.Clear (Read.scan j n q β)
      scan-exact {q = q} d j n β = Audit.exact Read.local n d β ∙ₑ Read.accurate j n q β
