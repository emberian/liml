{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigher where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Unit.Base using (tt*)
import ConversionLambda
import ConversionLambdaInterpretation
import ConversionSyntaxHigherPlan
import ConversionSyntaxReflected as C

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module P = ConversionSyntaxHigherPlan.Over Atom Edge
  module S = P.S

  -- The lexical telescope belongs to the value's sort. A program also
  -- specifies its initial key and its result family over the reached key.
  -- Neither one records any particular reply chosen by an execution.
  data Base : Type ℓ where
    proof : (Γ : S.Con) → S.Ty Γ → Base
    script : (Γ : S.Con) → S.Key Γ → S.Ty (S.names Γ) → Base

  module L = ConversionLambda.Over Base
  open L using (ground; _⇒_)
  Pr : (Γ : S.Con) → S.Ty Γ → L.Sort
  Pr Γ a = ground (proof Γ a)

  Pg : (Γ : S.Con) → S.Key Γ → S.Ty (S.names Γ) → L.Sort
  Pg Γ x a = ground (script Γ x a)

  data Op : L.Sort → Type ℓ where
    proofᵒ : ∀ {Γ a} → S.Tm Γ a → Op (Pr Γ a)
    quoteᵒ : ∀ {Γ x a} → P.Src.Code Γ x a → Op (Pg Γ x a)
    rebaseᵒ : ∀ {Γ Δ a} (σ : S.Sub Γ Δ) → Op (Pr Δ a ⇒ Pr Γ (S.pull a σ))
    spliceᵒ : ∀ {Γ Δ x a} (σ : S.Sub Γ Δ)
      → Op (Pg Δ x a ⇒ Pg Γ (S.at x σ) (S.pull a (S.lift-name σ)))
    answerᵒ : ∀ {Γ x a} → Op (Pr Γ (S.pull a (S.plug x)) ⇒ Pg Γ x a)
    chooseᵒ : ∀ {Γ x a} → Op (Pr Γ (S.bool Γ) ⇒ Pg Γ x a ⇒ Pg Γ x a ⇒ Pg Γ x a)
    handoffᵒ : ∀ {Γ x a} (tag : C.Channel) (q : S.Key Γ) (r : S.Key (Γ S.▻ S.reply q))
      → Op (Pr Γ (S.reply (S.gate x q))
             ⇒ Pg (Γ S.▻ S.reply q) r (S.pull a (S.lift-name S.drop)) ⇒ Pg Γ x a)
    clockᵒ : ∀ {Γ x y a} → x ≡ y → Op (Pg Γ y a ⇒ Pg Γ x a)
    sequenceᵒ : ∀ {Γ x a} (b : S.Ty (S.names Γ))
      → Op (Pg Γ x b ⇒ Pg (S.names Γ S.▻ b) (S.at S.last S.drop)
              (S.pull a (S.lift-name (P.Src.back b))) ⇒ Pg Γ x a)

  module T = L.Language Op
  module I = ConversionLambdaInterpretation.For Base Op

  Stage : Base → Type ℓ
  Stage (proof Γ a) = S.Tm Γ a
  Stage (script Γ x a) = P.Plan Γ x a

  synth : ∀ {A} → Op A → I.Val Stage A
  synth (proofᵒ v) = v
  synth (quoteᵒ c) = P.quoteᶜ c
  synth (rebaseᵒ σ) = λ t → S.inst t σ
  synth (spliceᵒ σ) = P.splice σ
  synth answerᵒ = P.answer
  synth chooseᵒ = P.choose
  synth (handoffᵒ tag q r) = λ w → P.handoff tag q w r
  synth (clockᵒ p) = P.clock p
  synth (sequenceᵒ b) = P.sequence b

  module Staging = I.Model Stage synth

  stage : ∀ {Γ x a} → T.Term L.ε (Pg Γ x a) → P.Plan Γ x a
  stage t = Staging.eval t tt*

  stage-proof : ∀ {Γ a} → T.Term L.ε (Pr Γ a) → S.Tm Γ a
  stage-proof t = Staging.eval t tt*

  stage-invariant : ∀ {Γ x a} {s t : T.Term L.ε (Pg Γ x a)} → s T.≈ t → stage s ≡ stage t
  stage-invariant eq = Staging.invariant eq tt*
