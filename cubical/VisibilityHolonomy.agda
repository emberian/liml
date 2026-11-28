{-# OPTIONS --cubical --safe --guardedness #-}
module VisibilityHolonomy where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.HLevels using (isPropΠ; isPropΠ2)
open import Cubical.Data.Bool using (Bool; true; false; not; _≟_)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.Relation.Nullary using (Discrete; Dec; yes; no)
open import Cubical.Relation.Nullary.HLevels using (isPropDiscrete)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)
import TwoPort as Port
import FiberGrowth
open FiberGrowth.Twisted using (pt; Options)
import ResidentProtocol as RP

-- Two reply charts meet along two seams. The same visibility mode is
-- carried across one seam, its opposite across the other. Options is
-- the existing FiberGrowth.Twisted family, including the authored swap.
Cut = Pushout pt pt
old fresh : Cut
old = inl tt
fresh = inr tt

private
  on-charts : ∀ {ℓ} {B : Cut → Type ℓ} → ((z : Cut) → isProp (B z)) →
              B old → B fresh → (z : Cut) → B z
  on-charts prop l r (inl tt) = l
  on-charts prop l r (inr tt) = r
  on-charts prop l r (push b i) = isProp→PathP (λ j → prop (push b j)) l r i

-- Labels cannot be chosen globally, but their equality can be decided
-- in every chart. The decision procedure itself respects the clock.
compare-mode : (z : Cut) → Discrete (Options z)
compare-mode = on-charts (λ z → isPropDiscrete) _≟_ _≟_

private
  verdict : ∀ {ℓ} {A : Type ℓ} → Dec A → Bool
  verdict (yes _) = true
  verdict (no _) = false

same-mode : (z : Cut) → Options z → Options z → Bool
same-mode z a b = verdict (compare-mode z a b)

-- A time-independent set Y permits an exact characterization of both
-- unary and binary readouts, including the coherence across the seams.
module Readouts {ℓ} (Y : Type ℓ) (setY : isSet Y) where
  Unary = (z : Cut) → Options z → Y
  Binary = (z : Cut) → Options z → Options z → Y

  unary-straight : (f : Unary) (a : Bool) → f old a ≡ f fresh a
  unary-straight f a i = f (push false i) a

  unary-crossed : (f : Unary) (a : Bool) → f old a ≡ f fresh (not a)
  unary-crossed f a = (λ i → f (push true i) (subst-filler Port.Address Port.swap a i))
                    ∙ cong (f fresh) (Port.rename a)

  unary-old : (f : Unary) (a : Bool) → f old false ≡ f old a
  unary-old f false = refl
  unary-old f true = unary-crossed f false ∙ sym (unary-straight f true)

  unary-classifier : Unary ≃ Y
  unary-classifier = isoToEquiv (iso (λ f → f old false) (λ y z a → y) (λ y → refl)
    (λ f → funExt (λ z → funExt (on-charts {B = λ x → (a : Options x) → f old false ≡ f x a}
      (λ x → isPropΠ (λ a → setY _ _))
      (unary-old f) (λ a → unary-old f a ∙ unary-straight f a) z))))

  binary-straight : (f : Binary) (a b : Bool) → f old a b ≡ f fresh a b
  binary-straight f a b i = f (push false i) a b

  binary-crossed : (f : Binary) (a b : Bool) → f old a b ≡ f fresh (not a) (not b)
  binary-crossed f a b =
    (λ i → f (push true i) (subst-filler Port.Address Port.swap a i)
                            (subst-filler Port.Address Port.swap b i))
    ∙ (λ i → f fresh (Port.rename a i) (Port.rename b i))

  -- The two orbits of a simultaneous swap are represented by these two
  -- pairs. The tag records equality of readings rather than their names.
  classify : Binary → Bool → Y
  classify f true = f old false false
  classify f false = f old false true

  observe : (Bool → Y) → Binary
  observe answers z a b = answers (same-mode z a b)

  private
    invert : (f : Binary) (a b : Bool) → f old a b ≡ f old (not a) (not b)
    invert f a b = binary-crossed f a b ∙ sym (binary-straight f (not a) (not b))

    old-pair : (f : Binary) (a b : Bool) → observe (classify f) old a b ≡ f old a b
    old-pair f false false = refl
    old-pair f false true  = refl
    old-pair f true  false = invert f false true
    old-pair f true  true  = invert f false false

  binary-classifier : Binary ≃ (Bool → Y)
  binary-classifier = isoToEquiv (iso classify observe
    (λ answers → funExt λ { false → refl ; true → refl })
    (λ f → funExt λ z → funExt λ a → funExt (on-charts
      {B = λ x → (a b : Options x) → observe (classify f) x a b ≡ f x a b}
      (λ x → isPropΠ2 (λ a b → setY _ _))
      (old-pair f) (λ a b → old-pair f a b ∙ binary-straight f a b) z a)))

-- The operational observation consumes two actual vat replies at the
-- current cut. Different receipts for one program select different values.
sensor : RP.Signature ℓ-zero ℓ-zero ℓ-zero
RP.Signature.World sensor = Cut
RP.Signature.Command sensor _ = Unit
RP.Signature.Answer sensor z _ = Options z
RP.Signature.next sensor z _ _ = z
module P = RP.Protocol sensor

resident : (z : Cut) → P.Program (λ _ → Bool) z
resident z = P.call tt λ a → P.call tt λ b → P.ret (same-mode z a b)

receipt : (z : Cut) → Options z → Options z → P.Play (resident z)
receipt z a b = a , b , tt*

result : (z : Cut) (a b : Options z) → P.value (resident z) (receipt z a b) ≡ same-mode z a b
result z a b = refl

repeated : P.value (resident old) (receipt old false false) ≡ true
repeated = refl

changed : P.value (resident old) (receipt old false true) ≡ false
changed = refl

-- Keeping a reflected key as the readout retains a higher observation:
-- two turns restore the camera mode while the carried schedule advances.
import ReflectedWinding as W
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.Data.Int using (ℤ; _+_)

VisibleCut = Σ Cut Options

straight : (a : Bool) → Path VisibleCut (old , a) (fresh , a)
straight a i = push false i , a

cross : (a : Bool) → Path VisibleCut (old , a) (fresh , not a)
cross false i = push true i , subst-filler Port.Address Port.swap false i
cross true i  = push true i , subst-filler Port.Address Port.swap true i

turn : (a : Bool) → Path VisibleCut (old , a) (old , not a)
turn a = cross a ∙ sym (straight (not a))

circuit : Path VisibleCut (old , false) (old , false)
circuit = turn false ∙ turn true

module Schedule (n : ℤ) where
  open W.Closed using (origin; replay; replay-compose; turns; count-replay; carry; carry-replay)
  Key = W.S.Key W.S.empty

  schedule : Cut → Key
  schedule (inl _) = origin
  schedule (inr _) = origin
  schedule (push false i) = origin
  schedule (push true i) = replay n i

  read-key : VisibleCut → Key
  read-key v = schedule (v .fst)

  leg : (a : Bool) → cong read-key (turn a) ≡ replay n
  leg false = cong-∙ read-key (cross false) (sym (straight true)) ∙ sym (rUnit (replay n))
  leg true = cong-∙ read-key (cross true) (sym (straight false)) ∙ sym (rUnit (replay n))

  schedule-path : cong read-key circuit ≡ replay (n + n)
  schedule-path = cong-∙ read-key (turn false) (turn true)
                ∙ (λ i → leg false i ∙ leg true i) ∙ replay-compose n n

  visible-winding : turns (cong read-key circuit) ≡ n + n
  visible-winding = cong turns schedule-path ∙ count-replay (n + n)

  carried-ticket : (ticket : ℤ) → carry (cong read-key circuit) ticket ≡ ticket + (n + n)
  carried-ticket ticket = cong (λ p → carry p ticket) schedule-path ∙ carry-replay (n + n) ticket
