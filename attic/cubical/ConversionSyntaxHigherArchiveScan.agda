{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherArchiveScan where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEq)
open import Cubical.Data.Nat.Base using (ℕ)
import ConversionSyntaxHigherGraft
import ConversionSyntaxHigherArchiveScanSplit
import ConversionSyntaxHigherRelatedReport
import ConversionSyntaxReplayScan
import ConversionSyntaxRelation
import ReflectedParametricGrowth

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  private module S = ConversionSyntaxRelation.Over Atom Edge using (module O)

  module Growth {m} (G : S.O.Ground m) (Fresh : S.O.Ground.World G → Type m) where
    private
      module E = ReflectedParametricGrowth.Install.Growth Atom Edge G Fresh using (R; rel)
      module D = ConversionSyntaxRelation.Over.For Atom Edge G E.R E.rel using (bridge)
      module Split = ConversionSyntaxHigherArchiveScanSplit.Source.Growth Atom Edge G Fresh using (module Images)
      module Detect = ConversionSyntaxHigherRelatedReport.Over.Growth Atom Edge G Fresh using (module At)
      module Models = ConversionSyntaxHigherGraft.Over.Models Atom Edge G E.R using (module Old; module New; module Family)
    module Old = Models.Old using (Prompt; program; start; result; Receipt; Snapshot; module Snapshot; take; launch)
    module New = Models.New using (Prompt; program; start; result; Receipt; Snapshot; module Snapshot; take; launch)
    module Read = ConversionSyntaxReplayScan.Source.Growth Atom Edge G Fresh using (Event; Report; Clear; scan; clear; found)

    module Compared (j : Old.Prompt) (k : New.Prompt) {z}
        (ValueR : ∀ {x y} → x ≡ y → Old.result j x → New.result k y → Type z) where
      private module Pair = Models.Family.Compared j k D.bridge ValueR using (module Rel; module At)
      private module Check = Detect.At (Old.result j) (New.result k) ValueR using (scan-exact)

      module At {w} (d : Pair.Rel.ProgramR w (Old.program j) (New.program k)) (n : ℕ) where
        module Graft = Pair.At d n using (Graft; Origins; origins; remaining; module Forward)
        report : (start : ℕ) → New.Snapshot k n → Read.Report
        report start b = Read.scan start n (New.program k) (New.Snapshot.prefix b)

        -- This quantifies over the receiver's actual saved instructions,
        -- their result family, and their reload path. The earlier witness
        -- carries a square comparing both restored residual programs.
        exact : (start : ℕ) (b : New.Snapshot k n) → Graft.Origins b ≃ Read.Clear (report start b)
        exact start b = Graft.origins b ∙ₑ Check.scan-exact d start n (New.Snapshot.prefix b)

        recover : (start : ℕ) (b : New.Snapshot k n) → Read.Clear (report start b) → Graft.Origins b
        recover start b = invEq (exact start b)


        module Images (start : ℕ) = Split.Images (report start) Graft.Origins (exact start)
          using (Inherited; NewlyDetected; partition; box; diamond; restrict; extensions)
