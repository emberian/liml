{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherArchivePortalCase where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (LiftIso)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Unit.Base using (tt*)
import ConversionLambda
import ConversionLambdaInterpretation
import ConversionSyntaxHigherArchivePortalEmbedding as Embedding

-- Object sorts are independent of the choice of archive classifier. This
-- lets a client reuse syntax across different installed classifiers.
module Slots {s} (Source : Type s) where
  data Base : Type s where
    inherited : Source → Base
    refused detail : Base

  module E = Embedding.Between Source Base inherited
  module L = ConversionLambda.Over Base

module Syntax {s} (Source : Type s) (C : ConversionLambda.Over.Sort Source → Type s)
              (input accepted : Source) where
  open Slots Source public
  open L using (ground; _⇒_)

  Input = ground (inherited input)
  Accepted = ground (inherited accepted)
  Refused = ground refused
  DetailSort = ground detail

  data Op : L.Sort → Type s where
    inheritedᵒ : ∀ {A} → C A → Op (E.sort A)
    routeᵒ : ∀ A → Op (Input ⇒ (Accepted ⇒ A) ⇒ (Refused ⇒ A) ⇒ A)
    originalᵒ : Op (Refused ⇒ Input)
    explainᵒ : Op (Refused ⇒ DetailSort)

  module T = L.Language Op
  module I = ConversionLambdaInterpretation.For Base Op
  module Code = E.Syntax C Op inheritedᵒ

  route : ∀ {Ξ} A → T.Term Ξ (Input ⇒ (Accepted ⇒ A) ⇒ (Refused ⇒ A) ⇒ A)
  route A = T.con (routeᵒ A)

  original : ∀ {Ξ} → T.Term Ξ (Refused ⇒ Input)
  original = T.con originalᵒ

  explain : ∀ {Ξ} → T.Term Ξ (Refused ⇒ DetailSort)
  explain = T.con explainᵒ

  dispatch : ∀ {Ξ A} → T.Term Ξ Input → T.Term Ξ (Accepted ⇒ A) → T.Term Ξ (Refused ⇒ A) → T.Term Ξ A
  dispatch {A = A} x yes no = T.app (T.app (T.app (route A) x) yes) no

module Values {s u r f} (Source : Type s) (F : Source → Type u) (Refusal : Type r) (Detail : Type f) where
  open Slots Source using (Base; inherited; refused; detail)
  v = ℓ-max u (ℓ-max r f)
  Value : Base → Type v
  Value (inherited b) = Lift {j = v} (F b)
  Value refused = Lift {j = v} Refusal
  Value detail = Lift {j = v} Detail

module Ext {s u} (Source : Type s) (C : ConversionLambda.Over.Sort Source → Type s)
           (F : Source → Type u) (actual : ∀ {A} → C A → ConversionLambdaInterpretation.For.Val Source C F A)
           (input accepted : Source) {r f} (Refusal : Type r) (Detail : Type f)
           (classify : F input → F accepted ⊎ Refusal) (image : Refusal → F input) (report : Refusal → Detail) where
  open Syntax Source C input accepted public
  open Values Source F Refusal Detail public
  open L using (_⇒_)

  module V = E.Values C Op F Value (λ b → LiftIso)

  private
    choose : ∀ {A} → (I.Val Value Accepted → I.Val Value A) → (I.Val Value Refused → I.Val Value A) →
      F accepted ⊎ Refusal → I.Val Value A
    choose yes no (inl a) = yes (lift a)
    choose yes no (inr r) = no (lift r)

  meaning : ∀ {A} → Op A → I.Val Value A
  meaning (inheritedᵒ {A} c) = V.up A (actual c)
  meaning (routeᵒ A) x yes no = choose {A} yes no (classify (lower x))
  meaning originalᵒ r = lift (image (lower r))
  meaning explainᵒ r = lift (report (lower r))

  module Eval = I.Model Value meaning
  eval : ∀ {A} → T.Term L.ε A → I.Val Value A
  eval t = Eval.eval t tt*

  module S = ConversionLambdaInterpretation.For Source C
  embed-exact : ∀ {Γ A} (t : Code.S.Term Γ A) (ρ : S.Env F Γ) →
    V.up A (S.Model.eval F actual t ρ) ≡ Eval.eval (Code.term t) (V.env Γ ρ)
  embed-exact = V.exact inheritedᵒ actual meaning (λ _ → refl)

  -- An equality from the classifier selects exactly one continuation.
  -- Its result sort may itself be a function, and both arms can use the
  -- variables of the surrounding archive program.
  module _ {Ξ A} (x : T.Term Ξ Input) (yes : T.Term Ξ (Accepted ⇒ A))
           (no : T.Term Ξ (Refused ⇒ A)) (ρ : I.Env Value Ξ) where
    on-accepted : (a : F accepted) → classify (lower (Eval.eval x ρ)) ≡ inl a →
      Eval.eval (dispatch x yes no) ρ ≡ Eval.eval yes ρ (lift a)
    on-accepted a = cong (choose {A} (Eval.eval yes ρ) (Eval.eval no ρ))

    on-refused : (r : Refusal) → classify (lower (Eval.eval x ρ)) ≡ inr r →
      Eval.eval (dispatch x yes no) ρ ≡ Eval.eval no ρ (lift r)
    on-refused r = cong (choose {A} (Eval.eval yes ρ) (Eval.eval no ρ))
