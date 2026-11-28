{-# OPTIONS --cubical --safe --guardedness #-}
module PureSourceErasure where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
import PurePresentation
import DependentSyntax
import PureWeakNormalization as W

module At {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) where
  module P = PurePresentation.Present X F
  module L = P.L
  open L
  open Raw using (Con; Ty; Tm; Sub; Fam; Section)
  private variable
    D G : Type ℓ
    A : Fam G
    u : Section A

  Carrier : Sort → Type
  Carrier (conS _) = W.Context
  Carrier (tyS _ _) = W.Ty
  Carrier (tmS _ _ _) = W.Term
  Carrier (subS _ _ _) = W.Sub

  action : ∀ {s} → Layer Carrier s → Carrier s
  action (node-empty , _) = W.empty
  action (node-extend , Γ , aT , _) = W.extend Γ aT
  action (node-name , _) = W.name
  action (node-boolT , _) = W.boolT
  action (node-evidence , t , _) = W.evidence t
  action (node-piT , a , b , _) = W.piT a b
  action (node-sigmaT , a , b , _) = W.sigmaT a b
  action (node-pathT , a , t , s , _) = W.pathT a t s
  action (node-codeT , Γ , a , _) = W.codeT Γ a
  action (node-tyInst , a , σ , _) = W.tyInst a σ
  action (node-top , _) = W.top
  action (node-trueT , _) = W.trueT
  action (node-falseT , _) = W.falseT
  action (node-ifT , m , b , t , f , _) = W.ifT m b t f
  action (node-lam , a , b , _) = W.lam a b
  action (node-app , f , a , _) = W.app f a
  action (node-pair , bt , a , b , _) = W.pair bt a b
  action (node-first , p , _) = W.first p
  action (node-second , p , _) = W.second p
  action (node-pathRefl , t , _) = W.pathRefl t
  action (node-pathSym , p , _) = W.pathSym p
  action (node-pathThen , p , q , _) = W.pathThen p q
  action (node-coe , bt , p , v , _) = W.coe bt p v
  action (node-coeSquare , bt , h , v , _) = W.coeSquare bt h v
  action (node-box , Γ , t , _) = W.box Γ t
  action (node-splice , b , σ , _) = W.splice b σ
  action (node-inst , t , σ , _) = W.inst t σ
  action (node-ident , _) = W.ident
  action (node-forget , _) = W.forget
  action (node-wk , _) = W.wk
  action (node-cons , σ , a , _) = W.cons σ a
  action (node-after , ρ , σ , _) = W.after ρ σ

  module Fold = P.Algebra Carrier action
  module E = P.Rec Fold.carrier Fold.method

  eraseCon : (Γ : Con G) → W.Context
  eraseCon = E.con-ind

  eraseTy : Ty G A → W.Ty
  eraseTy = E.ty-ind

  erase : Tm G A u → W.Term
  erase = E.tm-ind

  eraseSub : ∀ {s : G → D} → Sub G D s → W.Sub
  eraseSub = E.sub-ind
