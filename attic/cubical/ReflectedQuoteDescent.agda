{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedQuoteDescent where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Sigma using (Σ≡Prop)
import ReflectedContextualQuote

module Split {b c p} {Body : Type b} {Code : Type c}
  (reopen : Code → Body) (emit : Body → Code)
  (β : (t : Body) → reopen (emit t) ≡ t) (P : Body → Type p) where

  OnBodies = (t : Body) → P t
  OnCode = (z : Code) → P (reopen z)

  -- Replacing a code value by its emitted body changes the index of the
  -- observation. The splice/box path says how to carry the result back.
  Invariant : OnCode → Type (ℓ-max c p)
  Invariant f = (z : Code) → subst P (β (reopen z)) (f (emit (reopen z))) ≡ f z

  observe : OnBodies → OnCode
  observe g z = g (reopen z)

  invariant : (g : OnBodies) → Invariant (observe g)
  invariant g z = fromPathP (λ i → g (β (reopen z) i))

  read-body : OnCode → OnBodies
  read-body f t = subst P (β t) (f (emit t))

  read-observe : (g : OnBodies) → read-body (observe g) ≡ g
  read-observe g = funExt (λ t → fromPathP (λ i → g (β t i)))

  descent : ((t : Body) → isSet (P t)) → OnBodies ≃ Σ OnCode Invariant
  descent discrete = isoToEquiv (iso (λ g → observe g , invariant g)
    (λ obs → read-body (fst obs))
    (λ { (f , stable) → Σ≡Prop (λ h → isPropΠ (λ z → discrete (reopen z) _ _))
                                 (funExt stable) })
    read-observe)

  -- A stable numerical or set-valued observation determines a unique
  -- function on bodies. The observer itself lives in the metatheory.
  factors : OnCode → Type (ℓ-max (ℓ-max b c) p)
  factors f = Σ[ g ∈ OnBodies ] ((z : Code) → g (reopen z) ≡ f z)

  unique-factor : ((t : Body) → isSet (P t)) → (f : OnCode) → Invariant f →
                  isContr (factors f)
  unique-factor discrete f stable = (read-body f , stable) , λ where
    (g , agrees) → Σ≡Prop (λ h → isPropΠ (λ z → discrete (reopen z) _ _))
      (funExt (λ t → cong (subst P (β t)) (sym (agrees (emit t))) ∙
                     fromPathP (λ i → g (β t i))))

  -- For propositions the transport comparison follows from proof
  -- irrelevance, so an observer on all code values already descends.
  propositions : ((t : Body) → isProp (P t)) → OnBodies ≃ OnCode
  propositions prop = isoToEquiv (iso observe read-body
    (λ f → funExt (λ z → prop (reopen z) _ _)) read-observe)

module For {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module Q = ReflectedContextualQuote.For Atom Edge
  module S = Q.S

  -- Both carriers are actual reflected terms at one capture context.
  -- Their comparison uses the calculus's splice beta and identity
  -- substitution through Q.reopen-emit.
  module Observer {Θ : S.Con} {a : S.Ty Θ} {p} (P : S.Tm Θ a → Type p) =
    Split (λ (c : S.Tm Θ (S.codeT Θ a)) → Q.reopen c) Q.emit Q.reopen-emit P
