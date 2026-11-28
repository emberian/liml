{-# OPTIONS --cubical --safe --guardedness #-}
module GrownPortHandoff where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Univalence using (ua; uaβ; ~uaβ)
open import Cubical.Data.Bool using (Bool; false; true; false≢true; notEquiv)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import Cubical.Data.Maybe.Properties using (congMaybeEquiv; just-inj)
open import Cubical.Data.Sigma.Properties using (Σ≡Prop)
open import Cubical.HITs.PropositionalTruncation.Base using (squash₁)
import GenerativeRequestEcho
import GrowingPortStabilizer as Growth

module Three = Growth.Three
Chart = Three.G.Grown
standard = fst Three.new
Ticket : Chart → Type₁
Ticket x = Lift {j = ℓ-suc ℓ-zero} (fst x)

private
  shuffle = congMaybeEquiv notEquiv

twist : standard ≡ standard
twist = Σ≡Prop (λ _ → squash₁) (ua shuffle)

keeps-new : PathP (λ i → fst (twist i)) nothing nothing
keeps-new = toPathP {A = λ i → fst (twist i)} {x = nothing} {y = nothing} (uaβ shuffle nothing)

observed-twist : Three.new ≡ Three.new
observed-twist i = twist i , keeps-new i

module Reopen (sent : Maybe Bool) where
  private
    module E (p : standard ≡ standard) = GenerativeRequestEcho.Handoff.Captured.Reopen
      Chart Ticket standard (lift sent) p using (output; output-β)

  result : (standard ≡ standard) → Maybe Bool → Maybe Bool
  result p arriving = lower (E.output p (lift arriving))

  private
    read : (p : standard ≡ standard) (a : Maybe Bool) → result p a ≡ subst fst (sym p) a
    read p a = cong lower (E.output-β p (lift a) ∙ fromPathP {A = λ i → Ticket (p (~ i))}
      (λ j → lift (subst-filler fst (sym p) a j)))

    still : (a : Maybe Bool) → result refl a ≡ a
    still a = read refl a ∙ transportRefl a

    returned : (a : Maybe Bool) → result twist a ≡ invEq shuffle a
    returned a = read twist a ∙ ~uaβ shuffle a

  -- A matched response at the new port carries no evidence about the
  -- transposition of the two old cases in the resumed continuation.
  same-new : result refl nothing ≡ result twist nothing
  same-new = still nothing ∙ sym (returned nothing ∙ retEq shuffle nothing)

  different-old : result refl (just false) ≡ result twist (just false) → ⊥
  different-old h = false≢true (just-inj _ _ (sym (still (just false))
    ∙ h ∙ returned (just false) ∙ retEq shuffle (just true)))

  -- Both are loops at the same grown chart *and* agree on its marked
  -- address. Their saved clocks still carry observably different futures.
  distinct-marked-clocks : refl ≡ observed-twist → ⊥
  distinct-marked-clocks q = different-old (cong (λ w → result (cong fst w) (just false)) q)
