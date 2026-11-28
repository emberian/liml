{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherRelatedPlan where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (true; false)
import ReflectedRelationBase as B
import ConversionSyntaxHigherPlan
import ConversionSyntaxRelation
import ConversionSyntaxOperandsExecution

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module P = ConversionSyntaxHigherPlan.Over Atom Edge
    using (Plan; quoteᶜ; answer; choose; handoff; clock; sequence; splice)
  module O = B.Over Atom Edge using (Ground; GroundRel)
  module For {m} (G H : O.Ground m) (rel : O.GroundRel G H m) where
    module C = ConversionSyntaxRelation.Over.For Atom Edge G H rel
      using (module T; module Bind; at-port; at-path; fundamental)
    module K = ConversionSyntaxRelation.Over.For.K Atom Edge G H rel
      using (envR; KeyVal; Val; SubVal)
    module Old = ConversionSyntaxRelation.Over.For.Old Atom Edge G H rel using (resultR)
    module Bld = ConversionSyntaxHigherPlan.Over.For Atom Edge m using (compile-plan)
    module Left = ConversionSyntaxHigherPlan.Over.For.At Atom Edge m G using (perform; compile-exact)
    module Right = ConversionSyntaxHigherPlan.Over.For.At Atom Edge m H using (perform; compile-exact)
    module M = B.Over.Sem Atom Edge G using (env; val)
    module N = B.Over.Sem Atom Edge H using (env; val)
    module VM₀ = ConversionSyntaxOperandsExecution.Over.At Atom Edge m G using (run; adequate)
    module VM₁ = ConversionSyntaxOperandsExecution.Over.At Atom Edge m H using (run; adequate)

    plan-related : ∀ {Γ x a} (t : P.Plan Γ x a) {γ δ} (e : K.envR Γ γ δ) →
      C.T.ProgramR a {γ} {δ} e (K.KeyVal x γ δ e) (Left.perform t γ) (Right.perform t δ)
    plan-related (P.quoteᶜ s) {γ} {δ} e = C.fundamental s {γ} {δ} e
    plan-related {a = a} (P.answer t) {γ} {δ} e =
      Trees.retR (K.Val t γ δ e)
      where module Trees = C.T a {γ} {δ} e
    plan-related (P.choose flag l r) {γ} {δ} e
      with lower (M.val flag γ) | lower (N.val flag δ) | lower (K.Val flag γ δ e)
    ... | .true | .true | B.ttR = plan-related l {γ} {δ} e
    ... | .false | .false | B.ffR = plan-related r {γ} {δ} e
    plan-related {a = a} (P.handoff tag q w r k) {γ} {δ} e =
      Trees.callR (C.at-port tag
        (K.KeyVal q γ δ e , K.Val w γ δ e , λ v u t → K.KeyVal r (γ , v) (δ , u) (e , t)))
        (λ v u t → plan-related k {γ , v} {δ , u} (e , t))
      where module Trees = C.T a {γ} {δ} e
    plan-related {a = a} (P.clock {y = y} p k) {γ} {δ} e =
      Trees.callR (C.at-path (K.KeyVal y γ δ e) (λ i → K.KeyVal (p i) γ δ e))
        (λ _ _ _ → plan-related k {γ} {δ} e)
      where module Trees = C.T a {γ} {δ} e
    plan-related {a = a} (P.sequence b s k) {γ} {δ} e =
      Chain.Sequence.bindR (λ {z} {z′} {d} {v} {w} r →
        plan-related k {(γ , z) , v} {(δ , z′) , w} ((e , d) , r)) (plan-related s {γ} {δ} e)
      where
      module Chain = C.Bind.With (Old.resultR b {γ} {δ} e) (Old.resultR a {γ} {δ} e)
        (λ z v → Left.perform k ((γ , z) , v)) (λ z w → Right.perform k ((δ , z) , w))
    plan-related (P.splice σ t) {γ} {δ} e =
      plan-related t {M.env σ γ} {N.env σ δ} (K.SubVal σ γ δ e)

    -- Both machines rebuild lexical frames from operands. A path between
    -- the witness types carries any chosen evidence in either direction.
    abstract
      compilation-path : ∀ {Γ x a} (t u : P.Plan Γ x a) {γ δ} (e : K.envR Γ γ δ) →
        C.T.ProgramR a {γ} {δ} e (K.KeyVal x γ δ e) (Left.perform t γ) (Right.perform u δ) ≡
        C.T.ProgramR a {γ} {δ} e (K.KeyVal x γ δ e)
          (VM₀.run (Bld.compile-plan t) γ) (VM₁.run (Bld.compile-plan u) δ)
      compilation-path {x = x} {a} t u {γ} {δ} e i =
        C.T.ProgramR a {γ} {δ} e (K.KeyVal x γ δ e) (left (~ i)) (right (~ i))
        where
        left : VM₀.run (Bld.compile-plan t) γ ≡ Left.perform t γ
        left  = VM₀.adequate (Bld.compile-plan t) γ ∙ Left.compile-exact t γ
        right : VM₁.run (Bld.compile-plan u) δ ≡ Right.perform u δ
        right = VM₁.adequate (Bld.compile-plan u) δ ∙ Right.compile-exact u δ

    compile-related : ∀ {Γ x a} (t u : P.Plan Γ x a) {γ δ} (e : K.envR Γ γ δ) →
      C.T.ProgramR a {γ} {δ} e (K.KeyVal x γ δ e) (Left.perform t γ) (Right.perform u δ) →
      C.T.ProgramR a {γ} {δ} e (K.KeyVal x γ δ e)
        (VM₀.run (Bld.compile-plan t) γ) (VM₁.run (Bld.compile-plan u) δ)
    compile-related t u {γ} {δ} e = transport (compilation-path t u {γ} {δ} e)

    machine-related : ∀ {Γ x a} (t : P.Plan Γ x a) {γ δ} (e : K.envR Γ γ δ) →
      C.T.ProgramR a {γ} {δ} e (K.KeyVal x γ δ e)
        (VM₀.run (Bld.compile-plan t) γ) (VM₁.run (Bld.compile-plan t) δ)
    machine-related t {γ} {δ} e = compile-related t t {γ} {δ} e (plan-related t {γ} {δ} e)
