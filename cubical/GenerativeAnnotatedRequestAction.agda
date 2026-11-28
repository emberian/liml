{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeAnnotatedRequestAction where

open import Cubical.Foundations.Prelude
import PureLambdaSyntax as L
import GenerativeAnnotation as N
import GenerativeAnnotationTraversal as Tr
import GenerativeAnnotationLaws as Law
import GenerativeAnnotatedRequest as Raw
import GenerativeWirePacket as Wire

private variable
  Γ Δ Θ : L.Ctx

-- Keep the arriving reply free across both routes. Every operation visits
-- the four authored programs before evaluating or erasing their annotations.
move : Tr.Sub Γ Δ → Raw.Operands Γ → Raw.Operands Δ
move σ (Raw.frame k w d c) = Raw.frame (Tr.Move.expr σ k) (Tr.Move.expr σ w)
  (Tr.Move.expr (Tr.lift σ) d) (Tr.Move.expr (Tr.lift σ) c)

identity : (d : Raw.Operands Γ) → move Law.id d ≡ d
identity (Raw.frame k w d c) i = Raw.frame
  (Law.expr-id {σ = Law.id} (λ _ → refl) k i) (Law.expr-id {σ = Law.id} (λ _ → refl) w i)
  (Law.expr-id (Law.under-id {σ = Law.id} (λ _ → refl)) d i)
  (Law.expr-id (Law.under-id {σ = Law.id} (λ _ → refl)) c i)

compose : (σ : Tr.Sub Γ Δ) (τ : Tr.Sub Δ Θ) (d : Raw.Operands Γ) →
  move τ (move σ d) ≡ move (Law.then σ τ) d
compose σ τ (Raw.frame k w d c) i = Raw.frame (Law.expr-comp σ τ k i) (Law.expr-comp σ τ w i)
  (under-expr d i) (under-expr c i)
  where
  under : Law.SubSub.Rel (Tr.lift {a = L.ticket} σ) (Tr.lift τ) (Tr.lift (Law.then σ τ))
  under = Law.SubSub.under {σ = σ} {τ = τ} {υ = Law.then σ τ} (λ _ → refl)

  under-expr : ∀ {a} (t : N.ExprCode (_ L.▻ L.ticket) a) →
    Tr.Move.expr (Tr.lift τ) (Tr.Move.expr (Tr.lift σ) t) ≡ Tr.Move.expr (Tr.lift (Law.then σ τ)) t
  under-expr = Law.SubSub.expr {m = Tr.lift σ} {n = Tr.lift τ} {o = Tr.lift (Law.then σ τ)} under

same-wire : (σ : Tr.Sub Γ Δ) (τ : Tr.Sub Δ Θ) (d : Raw.Operands Γ) →
  Wire.emit (move τ (move σ d)) ≡ Wire.emit (move (Law.then σ τ) d)
same-wire σ τ d = cong Wire.emit (compose σ τ d)
