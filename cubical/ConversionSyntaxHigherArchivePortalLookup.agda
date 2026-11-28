{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherArchivePortalLookup where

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
import ConversionSyntaxHigherArchivePortalLookupDecision as Classify
import ConversionSyntaxHigherArchivePortal as Portal
import ConversionSyntaxHigherArchivePortalCase as Case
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
        open Classify.Over.Growth.Compared.At Atom Edge G Fresh j k values d n start public
          using (module Pair; Refusal; module Refusal; refuse; impossible; admit; lookup; lookup-path; admitted-image)
        private module S = Classify.Over.Growth.Compared.At Atom Edge G Fresh j k values d n start using (report)

        module Install (use : Pair.Warrant) where
          module P = Portal.Over.Models.Family.Compared.At.Forward Atom Edge G E.R j k D.bridge values d n
            (Pair.Warrant.answers use) using (Slot; Op; Value; actual; new; crossing)
          received = P.new (New.archive k n)

          private
            classify : P.Value received → Pair.Checked ⊎ Refusal
            classify b = lookup (lower b)
            previous : Refusal → P.Value received
            previous r = lift (Refusal.receiver r)
            detail : Refusal → ℕ × Read.Event
            detail r = Refusal.offset r , Refusal.event r

          module Lang where
            open Case.Syntax P.Slot P.Op received P.crossing public
              using (Input; Accepted; Refused; DetailSort; route; dispatch; original; explain)
            module L = Case.Slots.L P.Slot using (Sort; ground; _⇒_; Ctx; ε; _▻_; top; pop)
            module T = Case.Syntax.T P.Slot P.Op received P.crossing using (Term; var; lam; app; con; _≈_)
            module I = Case.Syntax.I P.Slot P.Op received P.crossing using (Env; Val)
            module Code = Case.Syntax.Code P.Slot P.Op received P.crossing using (term)
            open Case.Values P.Slot P.Value Refusal (ℕ × Read.Event) public using (Value)
            open Case.Ext P.Slot P.Op P.Value P.actual received P.crossing Refusal (ℕ × Read.Event)
              classify previous detail public using (eval; on-accepted; on-refused; embed-exact)
            module Eval = Case.Ext.Eval P.Slot P.Op P.Value P.actual received P.crossing Refusal (ℕ × Read.Event)
              classify previous detail using (eval; invariant)

          -- The two branch equations apply to open object-language callbacks,
          -- including callbacks that return further functions.
          module Branches {Γ A} (x : Lang.T.Term Γ Lang.Input)
              (yes : Lang.T.Term Γ (Lang.Accepted Lang.L.⇒ A))
              (no : Lang.T.Term Γ (Lang.Refused Lang.L.⇒ A)) (ρ : Lang.I.Env Lang.Value Γ) where
            b = lower (lower (Lang.Eval.eval x ρ))

            accepts : (p : S.report start b ≡ Read.clear) →
              Lang.Eval.eval (Lang.dispatch x yes no) ρ ≡
              Lang.Eval.eval yes ρ (lift (admit b (subst Read.Clear (sym p) tt*)))
            accepts p = Lang.on-accepted x yes no ρ _ (lookup-path b p)

            refuses : ∀ i e (p : S.report start b ≡ Read.found i e) →
              Lang.Eval.eval (Lang.dispatch x yes no) ρ ≡ Lang.Eval.eval no ρ (lift (refuse b i e p))
            refuses i e p = Lang.on-refused x yes no ρ _ (lookup-path b p)
