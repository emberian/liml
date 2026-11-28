{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherArchiveScanTerms where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit.Base using (tt*)
import ConversionSyntaxHigher
import ConversionSyntaxHigherArchiveScan
import ConversionSyntaxHigherArchiveScanQuantifiers
import ConversionSyntaxHigherRelation
import ConversionSyntaxHigherRelatedSubstitution
import ConversionSyntaxRelation
import ReflectedParametricGrowth

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  private module O = ConversionSyntaxRelation.Over.O Atom Edge using (Ground; module Ground)
  module H = ConversionSyntaxHigher.Over Atom Edge using (Pg; module T; module L)
  module Growth {m} (G : O.Ground m) (Fresh : O.Ground.World G → Type m) where
    private
      module Ext = ReflectedParametricGrowth.Install.Growth Atom Edge G Fresh using (R; rel)
      module D = ConversionSyntaxRelation.Over.For Atom Edge G Ext.R Ext.rel using (module K; module Old)
      module R = ConversionSyntaxHigherRelation.Over.For Atom Edge G Ext.R Ext.rel using (module X; module Y; fundamental)
      module Apply = ConversionSyntaxHigherRelatedSubstitution.Over.For Atom Edge G Ext.R Ext.rel
        using (module Substitutions; substituted)
      module Observers = ConversionSyntaxHigherArchiveScanQuantifiers.Over.Growth Atom Edge G Fresh using (module Compared)
      module Archive = ConversionSyntaxHigherArchiveScan.Over.Growth Atom Edge G Fresh
        using (module Old; module New; module Compared)

    module Closed {Γ x a} (t : H.T.Term H.L.ε (H.Pg Γ x a))
        (γ : R.X.M.Env Γ) (δ : R.Y.M.Env Γ) (e : D.K.envR Γ γ δ) where
      old = Archive.Old.launch t γ
      new = Archive.New.launch t δ
      module Pair = Archive.Compared old new (D.Old.resultR a {γ} {δ} e)
      private d = R.fundamental t tt* tt* tt* γ δ e
      module Scan (n : ℕ) = Pair.At d n
      module Images (n start : ℕ) = Observers.Compared.At old new (D.Old.resultR a {γ} {δ} e) d n start
        using (promote; Detected; module For)

    -- Each recipient compiles its own authored substitutions. In
    -- particular, a free variable may denote a method taking methods.
    module Instantiated {Ξ Γ x a} (t : H.T.Term Ξ (H.Pg Γ x a))
        (s u : H.T.Sub Ξ H.L.ε) (h : Apply.Substitutions.RelatedEntries s u tt* tt*)
        (γ : R.X.M.Env Γ) (δ : R.Y.M.Env Γ) (e : D.K.envR Γ γ δ) where
      old = Archive.Old.launch (H.T.substT s t) γ
      new = Archive.New.launch (H.T.substT u t) δ
      module Pair = Archive.Compared old new (D.Old.resultR a {γ} {δ} e)
      private d = Apply.substituted s u t tt* tt* h γ δ e
      module Scan (n : ℕ) = Pair.At d n
      module Images (n start : ℕ) = Observers.Compared.At old new (D.Old.resultR a {γ} {δ} e) d n start
        using (promote; Detected; module For)
