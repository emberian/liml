{-# OPTIONS --cubical --safe --guardedness #-}
module DependentIntrinsicHereditaryEta where

open import Cubical.Foundations.Prelude
import PureLambdaNormal as L
import DependentIntrinsicNeutral as NN
import DependentIntrinsicReadback as RR
import DependentInterfaceSyntax
import DependentInterface
import DependentIntrinsicEta as EE

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private
    module S = DependentInterfaceSyntax.Language K T Answers using (Form)
    module I = DependentInterface.Model K T using (Context; Family; Pi; Typed; extend; weaken; weaken-term; at; Sum; first; second; newest)

  -- Closing a neutral under η calls it at a fresh argument. Projecting a
  -- dependent pair also specializes the second component at the exact first
  -- projection. Structure supplies the declarations at these two new cuts.
  record Structure {Γ} (Ω : I.Context Γ) {a} (A : I.Family Ω a) : Type (ℓ-suc ℓ) where
    field
      reify : ∀ {x} → NN.Model.At.Neutral K T Answers Ω A x → RR.Model.At.Realizes K T Answers Ω A x
  open Structure public

  key : ∀ {Γ Ω} {A : I.Family {Γ} Ω L.key} → Structure Ω A
  reify (key {Ω = Ω} {A}) = NN.Model.atom-key K T Answers Ω A

  ticket : ∀ {Γ Ω} {A : I.Family {Γ} Ω L.ticket} → Structure Ω A
  reify (ticket {Ω = Ω} {A}) = NN.Model.atom-ticket K T Answers Ω A

  pi : ∀ {Γ a b} {Ω : I.Context Γ} {A : I.Family Ω a} {B : I.Family (I.extend Ω A) b} →
    S.Form Ω A → S.Form (EE.Model.At.Under₂ K T Answers Ω A B) (EE.Model.At.shifted K T Answers Ω A B) →
    Structure (I.extend Ω A) (I.weaken {Ω = Ω} {A = A} A) → Structure (I.extend Ω A) B →
    Structure Ω (I.Pi {Ω = Ω} A B)
  reify (pi {Ω = Ω} {A} {B} dA dB arg body) {x = f} n =
    RR.Model.At.preconvert K T Answers Ω Q.ΠAB {x = f} {y = Q.expand f}
      (L.eq-eta (fst f) , Q.pi-evidence f) (C.bind {y = Q.unbind f} dA (reify body body-neutral))
    where
    module Q = EE.Model.At K T Answers Ω A B using (ΠAB; Under; Aw; shifted; unbind; expand; pi-evidence)
    module C = RR.Model.Dep K T Answers Ω A B using (bind)
    module U = NN.Model.Dep K T Answers Q.Under Q.Aw Q.shifted using (app)
    fresh = I.newest {Ω = Ω} A
    f′ = I.weaken-term {Ω = Ω} {A = A} Q.ΠAB f
    body-neutral : NN.Model.At.Neutral K T Answers Q.Under B (Q.unbind f)
    body-neutral = U.app {f = f′} {x = fresh} dB
      (NN.Model.weaken K T Answers Ω Q.ΠAB A {x = f} dA n)
      (reify arg (NN.Model.variable-head K T Answers Ω A dA))

  sigma : ∀ {Γ a b} {Ω : I.Context Γ} {A : I.Family Ω a} {B : I.Family (I.extend Ω A) b} →
    S.Form Ω A → S.Form (I.extend Ω A) B → Structure Ω A →
    (∀ {x} → NN.Model.At.Neutral K T Answers Ω A x → Structure Ω (I.at {Ω = Ω} {A = A} B x)) →
    Structure Ω (I.Sum {Ω = Ω} A B)
  reify (sigma {Ω = Ω} {A} {B} dA dB lf rt) {x = p} n =
    RR.Model.At.preconvert K T Answers Ω Q.ΣAB {x = p} {y = Q.repack p}
      (L.eq-eta-pair (fst p) , Q.sigma-evidence p)
      (C.pack {x = x} {y = y} dB (reify lf l) (reify (rt {x = x} l) (U.second {z = p} dA dB n)))
    where
    module Q = EE.Model.At K T Answers Ω A B using (ΣAB; repack; sigma-evidence)
    module C = RR.Model.Dep K T Answers Ω A B using (pack)
    module U = NN.Model.Dep K T Answers Ω A B using (first; second)
    x = I.first {Ω = Ω} {A = A} {B = B} p
    y = I.second {Ω = Ω} {A = A} {B = B} p
    l = U.first {z = p} dA n

  reify-variable : ∀ {Γ a} (Ω : I.Context Γ) (A : I.Family Ω a) → S.Form Ω A →
    Structure (I.extend Ω A) (I.weaken {Ω = Ω} {A = A} A) →
    RR.Model.At.Realizes K T Answers (I.extend Ω A) (I.weaken {Ω = Ω} {A = A} A) (I.newest {Ω = Ω} A)
  reify-variable Ω A d shape = reify shape (NN.Model.variable-head K T Answers Ω A d)
