{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionLocality where

open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.Int using (ℤ; pos; 0≢1-ℤ)
open import Cubical.Data.Empty using (⊥)
import Cubical.HITs.S1.Base as Circle
import ResidentProtocol as RP
open RP.Signature
open import InteractionMachine

-- An arbitrary joint resident can listen to either participant. Probe it
-- on one port while the other receives no events. This constructs two
-- independent residents, each still at its own dependent world.
module Split {ℓ} (S T : RP.Signature ℓ ℓ ℓ) where
  joint = S ∥ T
  left : ∀ {s t} → Live joint (s , t) → Live S s
  offer (left n) = offer n .fst
  react (left n) a = left (react n (inl a))

  right : ∀ {s t} → Live joint (s , t) → Live T t
  offer (right n) = offer n .snd
  react (right n) b = right (react n (inr b))

  left-law : ∀ {s t} (l : Live S s) (r : Live T t) → left (beside l r) ≡ l
  offer (left-law l r i) = offer l
  react (left-law l r i) a = left-law (react l a) r i

  right-law : ∀ {s t} (l : Live S s) (r : Live T t) → right (beside l r) ≡ r
  offer (right-law l r i) = offer r
  react (right-law l r i) b = right-law l (react r b) i

  isolate : ∀ {s t} → Live joint (s , t) → Live joint (s , t)
  isolate n = beside (left n) (right n)

  Factors : ∀ {s t} → Live joint (s , t) → Type ℓ
  Factors {s} {t} n = Σ[ lr ∈ Live S s × Live T t ] (beside (lr .fst) (lr .snd) ≡ n)

  fixed : ∀ {s t} (n : Live joint (s , t)) → Factors n → isolate n ≡ n
  fixed n ((l , r) , p) = sym (cong isolate p) ∙ cong₂ beside (left-law l r) (right-law l r) ∙ p

  distribute : ∀ {s t} (n : Live joint (s , t)) → isolate n ≡ n → Factors n
  distribute n p = (left n , right n) , p

  -- This is a criterion for the existence of a split. Paths certifying
  -- a joint computation can themselves express nonlocal reactions.
  isolate-twice : ∀ {s t} (n : Live joint (s , t)) → isolate (isolate n) ≡ isolate n
  isolate-twice n = cong₂ beside (left-law (left n) (right n)) (right-law (left n) (right n))

module SharedPaths where
  readonly : Type → RP.Signature ℓ-zero ℓ-zero ℓ-zero
  World (readonly O) = Unit
  Command (readonly O) _ = O
  Answer (readonly O) _ _ = Unit
  next (readonly O) _ _ _ = tt

  L = readonly Circle.S¹
  R = readonly Unit
  J = L ∥ R
  constant : {O : Type} → O → Live (readonly O) tt
  offer (constant o) = o
  react (constant o) _ = constant o

  private
    Pair = Live L tt × Live R tt
    locals : Pair
    locals = constant Circle.base , constant tt

  join : Pair → Live J (tt , tt)
  join (l , r) = beside l r
  shared = join locals

  -- Make a higher identification between two copies of exactly the
  -- same pair. Only a receipt routed through the right-hand port can
  -- expose the winding on the left display.
  after : Circle.ΩS¹ → shared ≡ shared
  offer (after p i) = p i , tt
  react (after p i) (inl _) = shared
  react (after p i) (inr _) = shared

  seam : Circle.ΩS¹ → shared ≡ shared
  offer (seam p i) = Circle.base , tt
  react (seam p i) (inl _) = shared
  react (seam p i) (inr _) = after p i

  inspect-before inspect-after : Live J (tt , tt) → Circle.S¹
  inspect-before n = offer n .fst
  inspect-after n = offer (react n (inr tt)) .fst

  read-seam : (p : Circle.ΩS¹) → cong inspect-after (seam p) ≡ p
  read-seam p = refl

  identified : (n m : ℤ) → seam (Circle.intLoop n) ≡ seam (Circle.intLoop m) → n ≡ m
  identified n m h = sym (Circle.windingℤLoop n) ∙ cong (λ a → Circle.winding (cong inspect-after a)) h
                        ∙ Circle.windingℤLoop m

  -- At every intermediate point of a local path the left offer is
  -- definitionally unchanged by a right-only event.
  needs-joint-evidence : (n : ℤ) (p : locals ≡ locals)
                      → cong join p ≡ seam (Circle.intLoop n) → pos 0 ≡ n
  needs-joint-evidence n p h = sym (Circle.windingℤLoop (pos 0))
    ∙ cong Circle.winding (sym (cong (cong inspect-before) h) ∙ cong (cong inspect-after) h)
    ∙ Circle.windingℤLoop n

  one-turn-cannot-split : (p : locals ≡ locals) → cong join p ≡ seam (Circle.intLoop (pos 1)) → ⊥
  one-turn-cannot-split p h = 0≢1-ℤ (needs-joint-evidence (pos 1) p h)
