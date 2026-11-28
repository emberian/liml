{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherAdequacy where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Data.Bool.Base using (Bool; true; false; if_then_else_)
import ConversionSyntaxHigher as Higher
import ConversionSyntaxOperandsExecution

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module H = Higher.Over Atom Edge
  open H using (Base; proof; script; Pr; Pg; Op; Stage; synth)
  module P = H.P
  module S = H.S
  module I = H.I
  module L = H.L
  module T = H.T

  module At {m} (G : P.O.Ground m) where
    module M = P.O.Sem G
    module B = P.For m
    module E = B.At G
    module Source = P.Src.Run G
    module Tree = Source.L.P
    module VM = ConversionSyntaxOperandsExecution.Over.At Atom Edge m G

    -- Interpret a script at any compatible recipient environment. A
    -- caller may supply a different function, proof, or program at each
    -- free variable, including functions defined only in this ground.
    Live : Base → Type m
    Live (proof Γ a) = (γ : M.Env Γ) → M.El a γ
    Live (script Γ x a) = (γ : M.Env Γ) → Tree.Program (λ z → M.El a (γ , z)) (M.val-key x γ)

    meaning : ∀ {A} → Op A → I.Val Live A
    meaning (H.proofᵒ v) = M.val v
    meaning (H.quoteᵒ c) = Source.run c
    meaning (H.rebaseᵒ σ) v γ = v (M.env σ γ)
    meaning (H.spliceᵒ σ) p γ = p (M.env σ γ)
    meaning H.answerᵒ v γ = Tree.ret (v γ)
    meaning H.chooseᵒ b t f γ = if lower (b γ) then t γ else f γ
    meaning (H.handoffᵒ tag q r) w k γ = Tree.call
      (Source.query tag (M.val-key q γ , w γ , λ v → M.val-key r (γ , v))) (λ v → k (γ , v))
    meaning (H.clockᵒ p) k γ = Tree.call
      (Source.travel _ (cong (λ y → M.val-key y γ) p)) (λ _ → k γ)
    meaning (H.sequenceᵒ b) p k γ = Tree.bind (p γ) (λ z v → k ((γ , z) , v))

    module Direct = I.Model Live meaning

    Accurately : (b : Base) → Stage b → Live b → Type m
    Accurately (proof Γ a) v g = ∀ γ → M.val v γ ≡ g γ
    Accurately (script Γ x a) p f = ∀ γ → E.perform p γ ≡ f γ

    module R = I.Relation Stage Live Accurately

    choose-eval : ∀ {Γ x a} (b : S.Tm Γ (S.bool Γ)) (t f : P.Plan Γ x a) (γ : M.Env Γ)
      → E.perform (P.choose b t f) γ ≡ (if lower (M.val b γ) then E.perform t γ else E.perform f γ)
    choose-eval b t f γ with lower (M.val b γ)
    ... | true = refl
    ... | false = refl

    primitives : ∀ {A} (o : Op A) → R.Related A (synth o) (meaning o)
    primitives (H.proofᵒ _) _ = refl
    primitives (H.quoteᵒ _) _ = refl
    primitives (H.rebaseᵒ σ) v g h γ = h (M.env σ γ)
    primitives (H.spliceᵒ σ) p f h γ = h (M.env σ γ)
    primitives H.answerᵒ v g h γ = cong Tree.ret (h γ)
    primitives H.chooseᵒ b g hb t h ht f k hf γ =
      choose-eval b t f γ ∙ (λ i → if lower (hb γ i) then ht γ i else hf γ i)
    primitives (H.handoffᵒ tag q r) w g hw k f hk γ i = Tree.call
      (Source.query tag (M.val-key q γ , hw γ i , λ v → M.val-key r (γ , v)))
      (λ v → hk (γ , v) i)
    primitives (H.clockᵒ p) k f hk γ i = Tree.call
      (Source.travel _ (cong (λ q → M.val-key q γ) p)) (λ _ → hk γ i)
    primitives (H.sequenceᵒ b) p f hp k g hk γ i =
      Tree.bind (hp γ i) (λ z v → hk ((γ , z) , v) i)

    adequate : ∀ {Ξ A} (t : T.Term Ξ A) (ρ : I.Env Stage Ξ) (σ : I.Env Live Ξ) →
      R.RelatedEnv Ξ ρ σ → R.Related A (H.Staging.eval t ρ) (Direct.eval t σ)
    adequate = R.fundamental synth meaning primitives

    module Closed {Γ x a} (t : T.Term L.ε (Pg Γ x a)) (γ : M.Env Γ) where
      plan = H.stage t
      instructions = B.compile-plan plan
      source = Direct.eval t tt* γ
      executed = VM.run instructions γ

      abstract
        whole-tree : executed ≡ source
        whole-tree = VM.adequate instructions γ ∙ E.compile-exact plan γ ∙ adequate t tt* tt* tt* γ

        whole-tree-computes : whole-tree ≡ VM.adequate instructions γ ∙ E.compile-exact plan γ ∙ adequate t tt* tt* tt* γ
        whole-tree-computes = refl
