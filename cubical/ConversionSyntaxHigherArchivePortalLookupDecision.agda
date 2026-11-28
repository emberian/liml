{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherArchivePortalLookupDecision where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Unit.Base using (tt*)
import ReflectedRelationBase as Basis
import ReflectedParametricGrowth as Ext
import ConversionSyntaxRelation as Relation
import ConversionSyntaxReplayScan as Scan
import ConversionSyntaxHigherArchive as Archive
import ConversionSyntaxHigherArchiveScan as ArchiveScan
import ConversionSyntaxHigherArchivePortal as Portal
import ConversionSyntaxHigherGraft as Graft

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  private module O = Basis.Over Atom Edge using (Ground; module Ground)
  module Growth {m} (G : O.Ground m) (Fresh : O.Ground.World G → Type m) where
    private module E = Ext.Install.Growth Atom Edge G Fresh using (R; rel)
    private module D = Relation.Over.For Atom Edge G E.R E.rel using (bridge)
    module Read = Scan.Source.Growth Atom Edge G Fresh using (Event; module Event; Report; Clear; found; clear)
    module Old = Archive.Over.At Atom Edge G using (Prompt; Snapshot; module Snapshot; result; program; take)
    module New = Archive.Over.At Atom Edge E.R using (Prompt; Snapshot; result; program; archive)

    module Compared (j : Old.Prompt) (k : New.Prompt) {z}
        (values : ∀ {x y} → x ≡ y → Old.result j x → New.result k y → Type z) where
      private module Rel = Graft.Over.Models.Family.Compared.Rel Atom Edge G E.R j k D.bridge values using (ProgramR)

      module At {w} (d : Rel.ProgramR w (Old.program j) (New.program k)) (n start : ℕ) where
        private
          module Q = Graft.Over.Models.Family.Compared.At Atom Edge G E.R j k D.bridge values d n
            using (Graft; prefix-only; matched; Origins)
          module S = ArchiveScan.Over.Growth.Compared.At Atom Edge G Fresh j k values d n
            using (report; exact; recover)
        module Pair = Portal.Over.Models.Family.Compared.At Atom Edge G E.R j k D.bridge values d n
          using (Checked; checked; module Checked; Warrant; module Warrant; u)

        report = S.report

        -- A refusal retains the exact receiving snapshot, its first new event
        -- and the path identifying that event in this receipt's scan.
        record Refusal : Type Pair.u where
          constructor refuse
          field
            receiver : New.Snapshot k n
            offset : ℕ
            event : Read.Event
            occurred : S.report start receiver ≡ Read.found offset event

        impossible : ∀ (r : Refusal) (a : Old.Snapshot j n) → Q.Graft a (Refusal.receiver r) → ⊥
        impossible (refuse b i e found) a h = lower
          (subst Read.Clear found (S.exact start b .fst origin))
          where
          α = Old.Snapshot.prefix a
          origin : Q.Origins b
          origin = α , invEq (Q.prefix-only (Old.take j n α) b) (Q.matched {a} {b} h)

        Decision = Pair.Checked ⊎ Refusal

        admit : (b : New.Snapshot k n) → Read.Clear (S.report start b) → Pair.Checked
        admit b clear = Pair.checked (Old.take j n (fst origin)) b (snd origin)
          where origin = S.recover start b clear

        decide : (b : New.Snapshot k n) (out : Read.Report) → S.report start b ≡ out → Decision
        decide b Read.clear p = inl (admit b (subst Read.Clear (sym p) tt*))
        decide b (Read.found i e) p = inr (refuse b i e p)

        lookup : New.Snapshot k n → Decision
        lookup b = decide b (S.report start b) refl

        lookup-path : ∀ b {out} (p : S.report start b ≡ out) → lookup b ≡ decide b out p
        lookup-path b = J (λ out p → lookup b ≡ decide b out p) refl

        -- A clear proof recovers a particular source receipt and its graft
        -- to this receiver. The client keeps the original receiving image.
        admitted-image : ∀ b clear → Pair.Checked.after (admit b clear) ≡ b
        admitted-image b clear = refl

