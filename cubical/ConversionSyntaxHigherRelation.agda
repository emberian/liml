{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherRelation where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Bool.Base using (true; false)
import ReflectedRelationBase as B
import ConversionSyntaxHigher
import ConversionSyntaxHigherAdequacy
import ConversionSyntaxRelation

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module H = ConversionSyntaxHigher.Over Atom Edge using
    (Base; proof; script; Pr; Pg; Op; proofᵒ; quoteᵒ; rebaseᵒ; spliceᵒ; answerᵒ;
     chooseᵒ; handoffᵒ; clockᵒ; sequenceᵒ; Stage; module S; module T; module L; module I; module Staging)
  module O = B.Over Atom Edge using (Ground; GroundRel)
  module I = H.I using (Env; module Relation)

  module At {m} (G : O.Ground m) where
    open ConversionSyntaxHigherAdequacy.Over.At Atom Edge G public using (Live; meaning; adequate; module Closed)
    module M = B.Over.Sem Atom Edge G using (Env; El; env)
    module Direct = ConversionSyntaxHigherAdequacy.Over.At.Direct Atom Edge G using (eval; subEnv; eval-subst)
    module Tree = ConversionSyntaxHigherAdequacy.Over.At.Tree Atom Edge G using (Answer; Play; end; value)
    module R = ConversionSyntaxHigherAdequacy.Over.At.R Atom Edge G using (RelatedEnv)

  module For {m} (G G′ : O.Ground m) (rel : O.GroundRel G G′ m) where
    module X = At G
    module Y = At G′
    module C = ConversionSyntaxRelation.Over.For Atom Edge G G′ rel using
      (Related; at-port; at-path; fundamental; bridge; module T; module Bind)
    module K = ConversionSyntaxRelation.Over.For.K Atom Edge G G′ rel using (envR; El; Val; KeyVal; SubVal)
    private module Old = ConversionSyntaxRelation.Over.For.Old Atom Edge G G′ rel using (resultR)

    -- Both scripts are reopened in their own recipient's environment.
    -- A related call includes its warrant, reply relation and successor
    -- cut. A clock change includes a dependent square over both paths.
    BaseR : (b : H.Base) → X.Live b → Y.Live b → Type m
    BaseR (H.proof Γ a) v w = (γ : X.M.Env Γ) (δ : Y.M.Env Γ) (e : K.envR Γ γ δ) →
      K.El a γ δ e (v γ) (w δ)
    BaseR (H.script Γ x a) p q = (γ : X.M.Env Γ) (δ : Y.M.Env Γ) (e : K.envR Γ γ δ) →
      C.T.ProgramR a {γ} {δ} e (K.KeyVal x γ δ e) (p γ) (q δ)

    module R = I.Relation X.Live Y.Live BaseR

    primitives : ∀ {A} (o : H.Op A) → R.Related A (X.meaning o) (Y.meaning o)
    primitives (H.proofᵒ v) γ δ = K.Val v γ δ
    primitives (H.quoteᵒ c) γ δ e = C.fundamental c {γ} {δ} e
    primitives (H.rebaseᵒ σ) v w h γ δ e = h (X.M.env σ γ) (Y.M.env σ δ) (K.SubVal σ γ δ e)
    primitives (H.spliceᵒ σ) p q h γ δ e = h (X.M.env σ γ) (Y.M.env σ δ) (K.SubVal σ γ δ e)
    primitives (H.answerᵒ {a = a}) v w h γ δ e = T.retR (h γ δ e)
      where module T = C.T a {γ} {δ} e
    primitives H.chooseᵒ b c r t u h f g k γ δ e
      with lower (b γ) | lower (c δ) | lower (r γ δ e)
    ... | .true | .true | B.ttR = h γ δ e
    ... | .false | .false | B.ffR = k γ δ e
    primitives (H.handoffᵒ {a = a} tag q r) v w h f g k γ δ e =
      T.callR (C.at-port tag (K.KeyVal q γ δ e , h γ δ e ,
        λ z z′ d → K.KeyVal r (γ , z) (δ , z′) (e , d)))
        (λ z z′ d → k (γ , z) (δ , z′) (e , d))
      where module T = C.T a {γ} {δ} e
    primitives (H.clockᵒ {y = y} {a = a} p) f g k γ δ e =
      T.callR (C.at-path (K.KeyVal y γ δ e) (λ i → K.KeyVal (p i) γ δ e))
        (λ _ _ _ → k γ δ e)
      where module T = C.T a {γ} {δ} e
    primitives (H.sequenceᵒ {a = a} b) p q h f g k γ δ e =
      Chain.Sequence.bindR (λ {z} {z′} {d} {v} {w} r → k ((γ , z) , v) ((δ , z′) , w) ((e , d) , r))
        (h γ δ e)
      where
      module Chain = C.Bind.With (Old.resultR b {γ} {δ} e) (Old.resultR a {γ} {δ} e)
        (λ z v → f ((γ , z) , v)) (λ z′ w → g ((δ , z′) , w)) using (module Sequence)

    -- In particular, an arrow can be applied to two different functions
    -- once their action on every related argument has been supplied.
    fundamental : ∀ {Ξ A} (t : H.T.Term Ξ A) (ρ : I.Env X.Live Ξ) (τ : I.Env Y.Live Ξ) →
      R.RelatedEnv Ξ ρ τ → R.Related A (X.Direct.eval t ρ) (Y.Direct.eval t τ)
    fundamental = R.fundamental X.meaning Y.meaning primitives
