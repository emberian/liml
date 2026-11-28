{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionClockChart where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Int using (ℤ; pos; negsuc; _+_; _-_; pos0+; +Assoc)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop; ≃-×)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.Bool.Base using (false; true)
open import Cubical.Data.Empty.Base using (⊥)
import InteractionCircleAction as Clock

-- The old register can start at any integer and a resident may request
-- any signed turn. A receiver may use *any* set of states acted on by
-- these turns. The choice of its zero state determines every coherent
-- change of representation, including its behavior at intermediate cuts.
module To {ℓ} (B : Type ℓ) (discrete-paths : isSet B)
  (turn : B → ℤ → B) (rest : ∀ b → turn b (pos 0) ≡ b)
  (join : ∀ b i j → turn b (i + j) ≡ turn (turn b i) j) where

  Coherent : (ℤ → B) → Type ℓ
  Coherent f = (x d : ℤ) → f (x + d) ≡ turn (f x) d
  Charts = Σ (ℤ → B) Coherent

  make : B → Charts
  make b = turn b , join b

  determined : (chart : Charts) (x : ℤ) → fst chart x ≡ turn (fst chart (pos 0)) x
  determined (f , respects) x = cong f (pos0+ x) ∙ respects (pos 0) x

  classify : Charts ≃ B
  classify = isoToEquiv (iso (λ c → fst c (pos 0)) make rest
    (λ c → Σ≡Prop (λ f → isPropΠ λ x → isPropΠ λ d → discrete-paths _ _)
                  (funExt λ x → sym (determined c x))))

  -- A warrant can itself be a proof-relevant type. All visited cuts are
  -- charged, including the initial and final positions. Taking the empty
  -- path recovers the exact necessary condition on each individual cut.
  module Authority {g} (chart : Charts) (P : ℤ → Type g) (Q : B → Type g) where
    f = fst chart
    AtEveryCut = (x : ℤ) → P x ≃ Q (f x)

    Source : ℤ → List ℤ → Type g
    Source x [] = P x
    Source x (d ∷ ds) = P x × Source (x + d) ds
    Target : B → List ℤ → Type g
    Target b [] = Q b
    Target b (d ∷ ds) = Q b × Target (turn b d) ds

    Itineraries = (x : ℤ) (ds : List ℤ) → Source x ds ≃ Target (f x) ds

    carry : AtEveryCut → Itineraries
    carry payment x [] = payment x
    carry payment x (d ∷ ds) = ≃-× (payment x)
      (carry payment (x + d) ds ∙ₑ pathToEquiv (cong (λ b → Target b ds) (snd chart x d)))

    necessary : Itineraries → AtEveryCut
    necessary authority x = authority x []

-- Identity is a bijection on the encodings of individual signed tickets.
-- Applying a +1 command on opposite covers makes that bijection fail the
-- very first transition. Reflecting the register solves the action
-- equation, but the unchanged policy below rejects the reflected stop.
module Reversal where
  grant : ℤ → Type
  grant (pos 0) = Unit
  grant (pos 1) = Unit
  grant _ = ⊥

  old-middle : grant (Clock.act false (pos 0) (pos 1))
  old-middle = tt

  fresh-middle : grant (Clock.act true (pos 0) (pos 1)) → ⊥
  fresh-middle z = z

  -- +1 followed by -1 agrees at both endpoints even in raw ticket bytes.
  zero-total : Clock.degree (pos 1 ∷ negsuc 0 ∷ []) ≡ pos 0
  zero-total = refl
