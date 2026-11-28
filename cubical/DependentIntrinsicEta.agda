{-# OPTIONS --cubical --safe --guardedness #-}
module DependentIntrinsicEta where

open import Cubical.Foundations.Prelude
import PureLambdaNormal as L
import DependentInterfaceSyntax
import DependentInterfaceNormalization

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module S = DependentInterfaceSyntax.Language K T Answers
  module N = DependentInterfaceNormalization.Model K T
  open S using (module I)

  module At {Γ a b} (Ω : I.Context Γ) (A : I.Family Ω a)
    (B : I.Family (I.extend Ω A) b) where

    Under = I.extend Ω A
    Aw = I.weaken {Ω = Ω} {A = A} A
    Under₂ = I.extend Under Aw
    ΠAB = I.Pi {Ω = Ω} A B
    ΣAB = I.Sum {Ω = Ω} A B

    module Sum = N.At Ω ΣAB
    module Fun = N.At Ω ΠAB

    repack : Sum.Raw → Sum.Raw
    repack p = I.pack {Ω = Ω} {A = A} {B = B}
      (I.first {Ω = Ω} {A = A} {B = B} p)
      (I.second {Ω = Ω} {A = A} {B = B} p)

    sigma-expr : S.Form Ω A → S.Form Under B → ∀ {p} →
      S.Expr Ω ΣAB p → S.Expr Ω ΣAB (repack p)
    sigma-expr dA dB p = S.pair {A = A} {B = B} dB (S.first {A = A} {B = B} dA p)
      (S.second {A = A} {B = B} dA dB p)

    sigma-evidence : (p : Sum.Raw) → Sum.Over p (repack p) (L.eq-eta-pair (fst p))
    sigma-evidence p i γ = snd p γ

    -- Insert a variable below the argument. The codomain sees the newest
    -- value and its proof, while its old world is the base of the prior cut.
    shifted : I.Family Under₂ b
    shifted ((γ , z , hz) , x , hx) = B (γ , x , hx)

    unbind : Fun.Raw → I.Typed {Ω = Under} B
    unbind f = I.call {Ω = Under} {A = Aw} {B = shifted}
      (I.weaken-term {Ω = Ω} {A = A} ΠAB f) (I.newest {Ω = Ω} A)

    expand : Fun.Raw → Fun.Raw
    expand f = I.bind {Ω = Ω} {A = A} {B = B} (unbind f)

    pi-body : S.Form Ω A → S.Form Under₂ shifted → ∀ {f} → S.Expr Ω ΠAB f →
      S.Expr Under B (unbind f)
    pi-body dA dB f = S.app {A = Aw} {B = shifted} dB (S.wk dA f) (S.top dA)

    pi-expr : S.Form Ω A → S.Form Under₂ shifted → ∀ {f} → S.Expr Ω ΠAB f →
      S.Expr Ω ΠAB (expand f)
    pi-expr dA dB f = S.lam dA (pi-body dA dB f)

    pi-evidence : (f : Fun.Raw) → Fun.Over f (expand f) (L.eq-eta (fst f))
    pi-evidence (f , h) i γ x hx =
      subst-filler (ΠAB γ) (sym (I.D.rename-eval L.wk f (I.D.extend (I.env Ω γ) x))) (h γ) i x hx
