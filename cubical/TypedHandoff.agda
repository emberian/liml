{-# OPTIONS --cubical --safe --guardedness #-}
module TypedHandoff where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Transport using (subst⁻Subst; substSubst⁻)
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Data.Bool using (Bool; false; true; not; notnot; not≢const)
open import Cubical.Data.Empty.Base using (⊥)
import ResidentLanguage
import ResidentPortSyntax as Ports
import TwoPort as I

-- A vat requires evidence at the address being queried. The screenshot
-- retains an old address x, a destination y, a route p : x ≡ y and a
-- warrant at x. Its continuation returns the *reply* to x along p⁻¹.
module Handoff {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) where
  module M = ResidentLanguage.Machine X F (λ _ q → q)
  open M

  from to : Env → X
  from g = old₂ (fst (fst g))
  to g = new₂ (fst (fst g))

  source : Tm Env (λ _ → X) from
  source = inst (inst oldTerm wk) wk

  destination : Tm Env (λ _ → X) to
  destination = inst (inst top wk) wk

  outbound : (g : Env) → from g ≡ to g
  outbound g = snd (fst g)
  routeProof : Tm Env (λ g → from g ≡ to g) outbound
  routeProof = inst top wk

  Replies = Σ Env (λ g → F (to g))
  back : Tm Replies (λ _ → X) (λ z → from (fst z))
  back = inst source wk
  onReply : Tm Replies (λ z → F (from (fst z)))
                    (λ z → subst F (sym (outbound (fst z))) (snd z))
  onReply = coe (evidence top) (pathSym (inst routeProof wk)) top

  screenshot : Image envCon F
  screenshot = archive from source (evidence top)
    (demand destination (rehydrate ident) back (finish onReply))

  -- Exposes the exact request, including its transported warrant, and the
  -- return protocol for every admissible answer.
  request-β : (x y : X) (p : x ≡ y) (u : F x) →
    denote (body screenshot) (sourceEnv (x , y , p , u))
      ≡ P.call (y , subst F p u , (λ _ → x)) (λ v → P.ret (subst F (sym p) v))
  request-β x y p u = refl

  answer : (x y : X) (p : x ≡ y) (u : F x) (v : F y) → F x
  answer x y p u v = result (body screenshot) (sourceEnv (x , y , p , u)) (v , tt*)

  answer-β : (x y : X) (p : x ≡ y) (u : F x) (v : F y) →
               answer x y p u v ≡ subst F (sym p) v
  answer-β x y p u v = refl

  echo : (x y : X) (p : x ≡ y) (u : F x) → answer x y p u (subst F p u) ≡ u
  echo x y p u = subst⁻Subst F p u

-- Replay precisely the same reply at the same source and destination. The
-- archived path (id versus exchange of the anonymous ports) is the only
-- input that changes. At either bit it changes the returned answer.
Address : I.TwoPort → Type₁
Address T = Lift {j = ℓ-suc ℓ-zero} (I.Address T)

module PortHandoff = Handoff I.TwoPort Address

readReply : I.standard ≡ I.standard → Bool → Bool → Bool
readReply p u v = lower (PortHandoff.answer I.standard I.standard p (lift u) (lift v))

reply-stationary : (u v : Bool) → readReply refl u v ≡ v
reply-stationary u v = cong lower (substRefl {B = Address} {x = I.standard} (lift v))

reply-swapped : (u v : Bool) → readReply I.swap u v ≡ not v
reply-swapped u v = Ports.lower-subst {j = ℓ-suc ℓ-zero} I.Address (sym I.swap) v
  ∙ cong (subst I.Address (sym I.swap)) (sym (I.rename (not v) ∙ notnot v))
  ∙ subst⁻Subst I.Address I.swap (not v)

route-observable : (u v : Bool) → (readReply I.swap u v ≡ readReply refl u v) → ⊥
route-observable u v same =
  not≢const v (sym (reply-swapped u v) ∙ same ∙ reply-stationary u v)

-- The recorded route can itself be the return value of a resident acting
-- on a square. The remote vat receives a query at that interface and the
-- archive consumes its reply in a genuinely effectful run.
private
  T = Ports.run-interface Ports.identity-presentation
  loop = Ports.carried-square

square-reply : (u v : I.Address T) →
  Ports.read-port (lower (PortHandoff.answer T T loop (lift u) (lift v)))
    ≡ not (Ports.read-port v)
square-reply u v = cong Ports.read-port
                     (Ports.lower-subst {j = ℓ-suc ℓ-zero} I.Address (sym loop) v)
                 ∙ sym (notnot (Ports.read-port back))
                 ∙ cong not (sym measured)
  where
  back = subst I.Address (sym loop) v
  measured : Ports.read-port v ≡ not (Ports.read-port back)
  measured = sym (cong Ports.read-port (substSubst⁻ I.Address loop v))
           ∙ Ports.observed-bit back
