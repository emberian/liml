{-# OPTIONS --cubical --safe --guardedness #-}
module ObservedPortChart where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; invEq; invEquiv; _∙ₑ_; equivΠ; secEq; isContr→Equiv)
open import Cubical.Foundations.Equiv.Properties using (congEquiv; preCompEquiv)
open import Cubical.Foundations.HLevels using (isContr→isContrPath; isOfHLevelRespectEquiv; isPropIsContr)
open import Cubical.Foundations.Univalence using (univalence; ua; pathToEquiv)
open import Cubical.Data.Bool using (Bool; _≟_)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Maybe.Base using (Maybe)
open import Cubical.Data.Maybe.Properties using (discreteMaybe)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Sigma.Properties using (Σ-assoc-≃; Σ-cong-equiv-fst; Σ-contractSnd; Σ≡Prop; Σ≡PropEquiv; ΣPathTransport≃PathΣ; Σ-cong-equiv-snd)
open import Cubical.Data.Unit using (Unit; tt; isContrUnit)
open import Cubical.HITs.PropositionalTruncation.Base using (∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation.Properties as Trunc
open import Cubical.Relation.Nullary using (Discrete; yes)
import GenerativeRequestEcho as Echo
import GrowingPortStabilizer as G
import TwoPort as P
import GenerativeHandoffClockClassification as C

-- Named replies have an order. Each new observation picks an element
-- distinct from the ones already visible, over the same physical chart.
Observed : ℕ → Type₀ → Type₀
Observed zero X = Unit
Observed (suc n) X = Σ[ x ∈ X ] Observed n (P.Other X x)

Remaining : (n : ℕ) (X : Type₀) → Observed n X → Type₀
Remaining zero X _ = X
Remaining (suc n) X (x , tail) = Remaining n (P.Other X x) tail

add-ports : ℕ → Type₀ → Type₀
add-ports zero A = A
add-ports (suc n) A = Maybe (add-ports n A)

module Fiber (A : Type₀) (disc : Discrete A) where
  Cut : ℕ → Type₁
  Cut n = Σ[ c ∈ G.Chart (add-ports n A) ] Observed n (fst c)

  private
    discrete : (n : ℕ) → Discrete (add-ports n A)
    discrete zero = disc
    discrete (suc n) = discreteMaybe (discrete n)

  -- Forget just the named ports. All labellings of the unobserved ports
  -- remain available, with their full paths of reidentification.
  residual : (n : ℕ) → Cut n ≃ G.Chart A
  residual zero = Σ-contractSnd (λ _ → isContrUnit)
  residual (suc n) = invEquiv Σ-assoc-≃
    ∙ₑ Σ-cong-equiv-fst {B = λ c → Observed n (fst c)}
         (G.Grow.marked-successor (add-ports n A) (discrete n))
    ∙ₑ residual n

  carrier : (n : ℕ) (cut : Cut n) → Remaining n (fst (fst cut)) (snd cut) ≡ fst (fst (residual n) cut)
  carrier zero _ = refl
  carrier (suc n) (chart , mark , rest) =
    carrier n (G.Grow.remove (add-ports n A) (discrete n) (chart , mark) , rest)

  -- This applies to arbitrary higher proof-valued predicates. It gives
  -- a family on the residual chart, including the action of its loops.
  families : ∀ {ℓ} (n : ℕ) (Y : Type ℓ) → (G.Chart A → Y) ≃ (Cut n → Y)
  families n Y = preCompEquiv (residual n)

  other-choice : (n : ℕ) →
    ((z : Cut n) → Remaining n (fst (fst z)) (snd z)) ≃ ((w : G.Chart A) → fst w)
  other-choice n = equivΠ (residual n) (λ z → pathToEquiv (carrier n z))

  -- Any residual transport between marked cuts is exactly an
  -- equivalence of the complement carriers at those two cuts.
  clocks : (n : ℕ) (x y : Cut n) →
    (x ≡ y) ≃ (Remaining n (fst (fst x)) (snd x) ≃ Remaining n (fst (fst y)) (snd y))
  clocks n x y = congEquiv (residual n)
    ∙ₑ invEquiv (Σ≡PropEquiv (λ _ → squash₁))
    ∙ₑ univalence
    ∙ₑ pathToEquiv (λ i → carrier n x (~ i) ≃ carrier n y (~ i))

  -- An installed echo receives the ordered sample in one independent reply.
  -- For every outgoing permit, characterize precisely the external clock
  -- choices for which the actual returned value equals the saved sample.
  module Handoff (n : ℕ) (home remote : Cut n)
    (sent : Observed n (fst (fst home))) where
    private
      Port = G.Chart (add-ports n A)
      Reading : Port → Type₀
      Reading c = Observed n (fst c)
      Ticket : Port → Type₁
      Ticket c = Lift {j = ℓ-suc ℓ-zero} (Reading c)
      -- Back is the direction of a reply. Its reverse is the clock used
      -- at dispatch; the incoming value belongs to the independently
      -- specified remote cut.
      module Run (back : fst remote ≡ fst home) = Echo.Handoff.Captured.Reopen
        Port Ticket (fst home) (lift sent) (sym back) using (output; output-β)

    returned : fst remote ≡ fst home → Reading (fst home)
    returned back = lower (Run.output back (lift (snd remote)))

    private
      actual : (back : fst remote ≡ fst home) → returned back ≡ subst Reading back (snd remote)
      actual back = cong lower (Run.output-β back (lift (snd remote)) ∙ fromPathP
        {A = λ i → Ticket (back i)} (λ i → lift (subst-filler Reading back (snd remote) i)))

    Compatible = Σ[ back ∈ (fst remote ≡ fst home) ] (returned back ≡ snd home)
    observed : Compatible ≃ (remote ≡ home)
    observed = Σ-cong-equiv-snd (λ back → pathToEquiv (cong (_≡ snd home) (actual back)))
      ∙ₑ ΣPathTransport≃PathΣ remote home

    -- Returning exactly the observation leaves precisely these possible
    -- actions on the still unseen addresses of the two charts.
    unseen-action : Compatible ≃
      (Remaining n (fst (fst remote)) (snd remote) ≃ Remaining n (fst (fst home)) (snd home))
    unseen-action = observed ∙ₑ clocks n remote home

module One where
  private
    module F = Fiber Unit (λ _ _ → yes refl)
    point : G.Chart Unit
    point = Unit , ∣ idEquiv Unit ∣₁
    unique : isContr (G.Chart Unit)
    unique = point , λ { (X , size) → Σ≡Prop (λ _ → squash₁)
      (ua (isContr→Equiv isContrUnit (Trunc.rec isPropIsContr
            (λ e → isOfHLevelRespectEquiv 0 e isContrUnit) size))) }

  -- When just one address is still unobserved, every compatible clock
  -- between any two fully specified ordered observations is unique.
  faithful : (n : ℕ) (x y : F.Cut n) → isContr (x ≡ y)
  faithful n x y = isContr→isContrPath (isOfHLevelRespectEquiv 0 (invEquiv (F.residual n)) unique) x y

module Two where
  private module F = Fiber Bool _≟_
  cut : (n : ℕ) → F.Cut n
  cut n = invEq (F.residual n) P.standard

  -- With just two unobserved addresses, exposing any number of others
  -- still leaves a flip invisible. Choosing the next address uniformly
  -- would choose a default on an unlabelled two-port chart.
  hidden : (n : ℕ) → (cut n ≡ cut n) ≃ Bool
  hidden n = congEquiv (F.residual n)
    ∙ₑ pathToEquiv (cong (λ z → z ≡ z) (secEq (F.residual n) P.standard)) ∙ₑ C.two-classes

  no-uniform-next : (n : ℕ) → ((z : F.Cut n) → Remaining n (fst (fst z)) (snd z)) → ⊥
  no-uniform-next n f = P.no-default (fst (F.other-choice n) f)
