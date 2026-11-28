{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedRequestResult where

open import Cubical.Foundations.Prelude hiding (Sub; comp; empty)
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Data.Bool.Base using (Bool)
open import ReflectedRequestRouting
open O.S using (Key; _▻_; reply; reply-pull; drop; at; Tm)

receipt : ∀ {x} (t : M.P.Program Tickets x) → M.P.Play t → Σ Bool Tickets
receipt t p = M.P.end t p , M.P.value t p

-- Keep the dependent-pair path algebra independent of the normalized
-- program. Its intermediate endpoints are small and explicit.
private
  archive-receipt : ∀ {x} {u v : M.P.Program Tickets x} (p : u ≡ v) (t : M.P.Play u) →
    receipt v (subst M.P.Play p t) ≡ receipt u t
  archive-receipt p t i = receipt (p (~ i)) (subst-filler M.P.Play p t (~ i))

  module FromProvider {Γ} (q : Key Γ) (r : Key (Γ ▻ reply q)) where
    module F = Imported (reply q) (reply r)
    module U = F.Apply (reply-pull q drop)
    dest = at r U.actual
    reply-term : Tm U.Θ (reply dest)
    reply-term = N.cast (reply-pull r U.actual) U.result

    abstract
      result : (γ : M.Env Γ) (v : Tickets (M.val-key q γ)) →
        let env = (γ , (λ b → serve (M.val-key r (γ , b)))) , v in
        M.val reply-term env ≡ serve (M.val-key dest env)
      result γ v =
        let env = (γ , (λ b → serve (M.val-key r (γ , b)))) , v in
        sym (V.cast-value (reply-pull r U.actual) U.result env) ∙ U.result-read env

      packet : (γ : M.Env Γ) (v : Tickets (M.val-key q γ)) (b : Bool) →
        let env = (γ , (λ y → serve (M.val-key r (γ , y)))) , v in
        M.val-key dest env ≡ b → Path (Σ Bool Tickets)
          (M.val-key dest env , M.val reply-term env) (b , serve b)
      packet γ v b p =
        let env = (γ , (λ y → serve (M.val-key r (γ , y)))) , v in
        cong (λ z → M.val-key dest env , z) (result γ v) ∙ cong (λ t → t , serve t) p

  module Actual = FromProvider qA selected

  provider-receipt : (v : Bool) → receipt model (v , tt*) ≡ (v , serve v)
  provider-receipt v = Actual.packet selector v v (routes v)

-- These endpoints live in a dependent sum. For true the result is a
-- Unit ticket, while for false it is a Boolean ticket.
returns : (v : Bool) → receipt executable (play v) ≡ (v , serve v)
returns v = archive-receipt (sym compile) (v , tt*) ∙ provider-receipt v
