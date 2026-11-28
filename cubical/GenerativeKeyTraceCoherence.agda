{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeKeyTraceCoherence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (lUnit; assoc)
open import Cubical.Foundations.Path using (compPathl-cancel)
open import Cubical.Foundations.Transport using (substComposite)
import PureLambdaSyntax as L
import PureLambdaDirected as P
import PureLambdaDenotation
import GenerativeAnnotation as N
import GenerativeKeyContraction as K
import GenerativeKeyTrace as T
import GenerativeCheckpointWarrants
import GenerativeWireImage as I

module Model {ℓ} (Key Ticket : Type ℓ) (E : Key → Ticket → Type ℓ) where
  module D = PureLambdaDenotation.Model Key Ticket
  private module Payment = GenerativeCheckpointWarrants.Model Key Ticket E

  -- Resuming after a prefix, then running the suffix, induces the same
  -- higher key path and transports precisely the same independent witness.
  module At {Γ} (ρ : D.Env Γ) where
    key-path : ∀ {ss} {x y : N.ExprCode Γ L.key} → T.Steps ss x y → D.eval (N.term x) ρ ≡ D.eval (N.term y) ρ
    key-path t = D.sound (P.equation (T.directed t)) ρ

    paste : ∀ {xs ys} {x y z : N.ExprCode Γ L.key} (t : T.Steps xs x y) (u : T.Steps ys y z) →
      key-path (T.append t u) ≡ key-path t ∙ key-path u
    paste T.done u = lUnit (key-path u)
    paste (T.more e _ t) u = cong (D.sound (K.equation e) ρ ∙_) (paste t u)
      ∙ assoc (D.sound (K.equation e) ρ) (key-path t) (key-path u)

    carry : ∀ {xs ys} {x y z : N.ExprCode Γ L.key} (t : T.Steps xs x y) (u : T.Steps ys y z)
      {a : Ticket} (h : E (D.eval (N.term x) ρ) a) →
      subst (λ k → E k a) (key-path (T.append t u)) h ≡
      subst (λ k → E k a) (key-path u) (subst (λ k → E k a) (key-path t) h)
    carry t u {a} h = cong (λ p → subst (λ k → E k a) p h) (paste t u)
      ∙ substComposite (λ k → E k a) (key-path t) (key-path u) h

    -- A future externally supplied retargeting is still observable, even
    -- if its endpoints and the final key program are the same.
    residual-clock : ∀ {ss} {x y : N.ExprCode Γ L.key} (t : T.Steps ss x y) {z : Key}
      (p : D.eval (N.term y) ρ ≡ z) → sym (key-path t) ∙ (key-path t ∙ p) ≡ p
    residual-clock t p = compPathl-cancel (sym (key-path t)) p

  module Closed {im} (o : I.Origin im) {ss} (t : T.Trail o ss) (ρ : D.Env (I.Image.spine im))
    (η : Payment.W.WEnv (T.Closed.T o t) ρ) where
    open Payment.Witness o (fst t) (T.directed (snd t)) ρ η public
