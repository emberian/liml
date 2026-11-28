{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherArchiveScanQuantifiers where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; idEquiv; invEquiv; fiber)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma using (_×_; Σ-cong-equiv; Σ-cong-equiv-fst; fiberProjEquiv)
open import Cubical.Data.Sum using (_⊎_; ⊎-equiv)
import ConversionSyntaxHigherArchiveScan
import ConversionSyntaxHigherArchiveScanCanonical
import ConversionSyntaxHigherArchiveScanSplit
import ConversionSyntaxRelation
import ConversionSyntaxReplay
import ReflectedParametricGrowth

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  private module S = ConversionSyntaxRelation.Over Atom Edge using (module O)
  module Growth {m} (G : S.O.Ground m) (Fresh : S.O.Ground.World G → Type m) where
    private
      module E = ReflectedParametricGrowth.Install.Growth Atom Edge G Fresh using (R; rel)
      module D = ConversionSyntaxRelation.Over.For Atom Edge G E.R E.rel using (bridge)
      module Replay = ConversionSyntaxReplay.Source.Growth Atom Edge G Fresh using (forward)
      module Split = ConversionSyntaxHigherArchiveScanSplit.Source.Growth Atom Edge G Fresh using (module Images)
      module Canon = ConversionSyntaxHigherArchiveScanCanonical.Over.Models Atom Edge G E.R using (module Family)
      module Audit = ConversionSyntaxHigherArchiveScan.Over.Growth Atom Edge G Fresh
        using (module Old; module New; module Compared; module Read)
    module Old = Audit.Old
    module New = Audit.New

    module Compared (j : Old.Prompt) (k : New.Prompt) {z}
        (V : ∀ {x y} → x ≡ y → Old.result j x → New.result k y → Type z) where
      private module Pair = Canon.Family.Compared j k D.bridge V using (module At; module Rel)
      private module Match = Audit.Compared j k V using (module At)

      module At {w} (d : Pair.Rel.ProgramR w (Old.program j) (New.program k)) (n start : ℕ) where
        private module Archive = Match.At d n using (report; exact; module Graft)
        private module Older = Pair.At.With d n Replay.forward using (promote; some; every)
        private
          receive : New.Receipt k n → New.Snapshot k n
          receive = New.take k n
          check : New.Receipt k n → Audit.Read.Report
          check β = Archive.report start (receive β)
        module Cases = Split.Images {Image = New.Receipt k n} check
          (λ β → Archive.Graft.Origins (receive β)) (λ β → Archive.exact start (receive β))
        promote = Older.promote
        Detected = Cases.NewlyDetected

        -- P may inspect the restored machine, its witness and its particular
        -- launching history. Each new branch keeps its event and absolute offset.
        module For {v} (P : New.Snapshot k n → Type v) where
          private
            Q : New.Receipt k n → Type v
            Q β = P (receive β)

          diamond : Σ (New.Receipt k n) Q ≃
            ((Σ[ α ∈ Old.Receipt j n ] Q (promote α)) ⊎ (Σ[ f ∈ Detected ] Q (f .fst)))
          diamond = Cases.diamond Q ∙ₑ ⊎-equiv (Older.some Q) (idEquiv _)

          box : ((β : New.Receipt k n) → Q β) ≃
            (((α : Old.Receipt j n) → Q (promote α)) × ((f : Detected) → Q (f .fst)))
          box = Cases.box Q ∙ₑ Σ-cong-equiv (Older.every Q) (λ _ → idEquiv _)

          restrict : ((β : New.Receipt k n) → Q β) → ((α : Old.Receipt j n) → Q (promote α))
          restrict all α = all (promote α)

          -- Extending a particular archived proof requires compatibility
          -- with that exact family of proofs on every replayed receipt.
          extensions : (old : (α : Old.Receipt j n) → Q (promote α)) →
            fiber restrict old ≃ ((f : Detected) → Q (f .fst))
          extensions old = Σ-cong-equiv-fst {B = λ pair → pair .fst ≡ old} box
            ∙ₑ invEquiv (fiberProjEquiv _ (λ _ → (f : Detected) → Q (f .fst)) old)
