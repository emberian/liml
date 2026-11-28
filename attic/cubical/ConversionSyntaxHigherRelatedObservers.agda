{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherRelatedObservers where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Nat.Base using (ℕ)
import ConversionSyntaxHigher
import ConversionSyntaxRelation
import ConversionSyntaxHigherRelation
import ConversionSyntaxHigherRelatedHead as Heads
import ConversionSyntaxHigherRelatedReport
import ReflectedParametricGrowth
import HandlerFrontier

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  open ConversionSyntaxRelation.Over Atom Edge using (module Src; module O)
  private
    open ConversionSyntaxHigher.Over Atom Edge using (Pg)
    module Tm = ConversionSyntaxHigher.Over.T Atom Edge using (Term)
    module I = ConversionSyntaxHigher.Over.I Atom Edge using (Env)

  module Between {m} (G G′ : O.Ground m) (rel : O.GroundRel G G′ m) where
    module Live = ConversionSyntaxHigherRelation.Over.For Atom Edge G G′ rel using (module X; module Y; module K; module R; fundamental)

    module Terms {Ξ Γ x a} (t : Tm.Term Ξ (Pg Γ x a))
        (ρ : I.Env Live.X.Live Ξ) (τ : I.Env Live.Y.Live Ξ) (η : Live.R.RelatedEnv Ξ ρ τ)
        (γ : Live.X.M.Env Γ) (δ : Live.Y.M.Env Γ) (e : Live.K.envR Γ γ δ) where
      module W = Heads.Over.Between.At Atom Edge G G′ rel a γ δ e using (A; B; values; module T; module F; module Runs)
      left = Live.X.Direct.eval t ρ γ
      right = Live.Y.Direct.eval t τ δ
      comparison : W.T.ProgramR (Live.K.KeyVal x γ δ e) left right
      comparison = Live.fundamental t ρ τ η γ δ e

      open W.Runs comparison public using (module After)

  module Growth {m} (G : O.Ground m) (Fresh : O.Ground.World G → Type m) where
    private
      module Ext = ReflectedParametricGrowth.Install.Growth Atom Edge G Fresh using (R; rel)
      module Live = ConversionSyntaxHigherRelation.Over.For Atom Edge G Ext.R Ext.rel using (module X; module Y; module R; module K)
      module LC = HandlerFrontier.Checkpoints (Src.Run.signature G) using (Trace)
      module RC = HandlerFrontier.Checkpoints (Src.Run.signature Ext.R) using (Trace)
    module Check = ConversionSyntaxHigherRelatedReport.Over.Growth Atom Edge G Fresh using (module Read; module At)

    module Terms {Ξ Γ x a} (t : Tm.Term Ξ (Pg Γ x a))
        (ρ : I.Env Live.X.Live Ξ) (τ : I.Env Live.Y.Live Ξ) (η : Live.R.RelatedEnv Ξ ρ τ)
        (γ : Live.X.M.Env Γ) (δ : Live.Y.M.Env Γ) (e : Live.K.envR Γ γ δ) where
      module Run = Between.Terms G Ext.R Ext.rel
        t ρ τ η γ δ e using (left; right; comparison; module W; module After)
      module Scan = Check.At Run.W.A Run.W.B Run.W.values using (scan-exact; module Audit)

      module After (n : ℕ) (α : LC.Trace n Run.left) (β : RC.Trace n Run.right)
                   (h : Run.W.F.PrefixR n Run.comparison α β) where
        module Rest = Run.After n α β h using (right; residual)

        -- The event's index counts replies from the start of the script.
        -- A clear suffix supplies its old replies at this archived cut.
        suffix-report : (k : ℕ) (suffix : RC.Trace k Rest.right) →
          Scan.Audit.Origins k Rest.residual suffix ≃ Check.Read.Clear (Check.Read.scan n k Rest.right suffix)
        suffix-report = Scan.scan-exact Rest.residual n
