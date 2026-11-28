{-# OPTIONS --safe --cubical --guardedness #-}
module GrowingPortStabilizer where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; equivΠ; invEquiv; invEq)
open import Cubical.Foundations.Equiv.Properties using (congEquiv; preCompEquiv)
open import Cubical.Foundations.HLevels using (Π-contractDom)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Pointed.Base using (Pointed; ua∙)
open import Cubical.Foundations.Univalence using (ua; uaβ; pathToEquiv)
open import Cubical.Data.Bool using (Bool; false; true; _≟_)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import Cubical.Data.Maybe.Properties using (discreteMaybe; congMaybeEquiv; ¬just≡nothing)
open import Cubical.Data.Sigma.Properties using (Σ≡Prop; Σ-cong-equiv-fst; Σ-cong-equiv-snd)
open import Cubical.HITs.PropositionalTruncation.Base using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation.Properties as Trunc
open import Cubical.Relation.Nullary using (Discrete; no; yes; isProp¬; EquivPresDiscrete)
open import Cubical.Relation.Nullary.HLevels using (isPropDiscrete)
import GenerativeHandoffClockClassification as Clock
import TwoPort as Port
import TwoPortTicketDescent as Descent

-- A chart certifies cardinality but stores no chosen naming.
Chart : Type₀ → Type₁
Chart S = Σ[ X ∈ Type₀ ] ∥ S ≃ X ∥₁

module _ {X : Type₀} where
  private
    other-path : {m : X} {a b : Port.Other X m} → fst a ≡ fst b → a ≡ b
    other-path = Σ≡Prop (λ _ → isProp¬ _)

  -- Restore the removed point as the new constructor. Decidable address
  -- equality suffices; no ordering of the remaining addresses is used.
  module Split (d : Discrete X) (m : X) where
    put : Maybe (Port.Other X m) → X
    put nothing = m
    put (just v) = fst v

    take : X → Maybe (Port.Other X m)
    take x with d x m
    ... | yes _ = nothing
    ... | no apart = just (x , apart)

    private
      put-take : (x : X) → put (take x) ≡ x
      put-take x with d x m
      ... | yes eq = sym eq
      ... | no  _ = refl

      take-put : (v : Maybe (Port.Other X m)) → take (put v) ≡ v
      take-put nothing with d m m
      ... | yes _ = refl
      ... | no apart = Empty.rec (apart refl)
      take-put (just (x , apart)) with d x m
      ... | yes eq = Empty.rec (apart eq)
      ... | no _ = cong just (other-path refl)

    restore : Maybe (Port.Other X m) ≃ X
    restore = isoToEquiv (iso put take put-take take-put)

  complement : X ≃ Port.Other (Maybe X) nothing
  complement = isoToEquiv (iso (λ x → just x , ¬just≡nothing) untag both (λ _ → refl))
    where
    untag : Port.Other (Maybe X) nothing → X
    untag (nothing , apart) = Empty.rec (apart refl)
    untag (just x , _) = x
    both : (v : Port.Other (Maybe X) nothing) → (just (untag v) , ¬just≡nothing) ≡ v
    both (nothing , apart) = Empty.rec (apart refl)
    both (just _ , _) = Σ≡Prop (λ _ → isProp¬ _) refl

module Grow (A : Type₀) (d : Discrete A) where
  Grown = Chart (Maybe A)
  Marked = Σ Grown fst

  private
    -- Exchange the new address with an arbitrary old one before
    -- removing it. Equal and unequal branches retain their witnesses.
    module Swap (a : A) where
      swap : Maybe A → Maybe A
      swap nothing = just a
      swap (just y) with d y a
      ... | yes _ = nothing
      ... | no _ = just y

      here : swap (just a) ≡ nothing
      here with d a a
      ... | yes _ = refl
      ... | no apart = Empty.rec (apart refl)

      away : (y : A) → (y ≡ a → ⊥) → swap (just y) ≡ just y
      away y apart with d y a
      ... | yes eq = Empty.rec (apart eq)
      ... | no _ = refl

      twice : (x : Maybe A) → swap (swap x) ≡ x
      twice nothing = here
      twice (just y) with d y a
      ... | yes eq = cong just (sym eq)
      ... | no apart = away y apart

      equiv : Maybe A ≃ Maybe A
      equiv = isoToEquiv (iso swap swap twice twice)

    point : (m : Maybe A) → Path (Pointed ℓ-zero) (Maybe A , nothing) (Maybe A , m)
    point nothing = refl
    point (just a) = ua∙ (Swap.equiv a) refl

    local : (X : Type₀) → Type₀
    local X = (m : X) → ∥ A ≃ Port.Other X m ∥₁
    labeled : local (Maybe A)
    labeled m = ∣ complement ∙ₑ pathToEquiv (cong (λ z → Port.Other (fst z) (snd z)) (point m)) ∣₁

    discrete : (I : Grown) → Discrete (fst I)
    discrete (X , label) = Trunc.rec isPropDiscrete (λ e → EquivPresDiscrete e (discreteMaybe d)) label

  remove : Marked → Chart A
  remove ((X , label) , m) = Port.Other X m ,
    Trunc.rec squash₁ (λ e → subst local (ua e) labeled m) label

  add : Chart A → Marked
  add (X , label) = (Maybe X , Trunc.map congMaybeEquiv label) , nothing

  private
    remove-add : (I : Chart A) → remove (add I) ≡ I
    remove-add I = Σ≡Prop (λ _ → squash₁) (ua (invEquiv complement))

    add-remove : (z : Marked) → add (remove z) ≡ z
    add-remove (I , m) i = path i , toPathP {A = λ j → fst (path j)} {x = nothing} {y = m} (uaβ e nothing) i
      where
      e = Split.restore (discrete I) m
      path : fst (add (remove (I , m))) ≡ I
      path = Σ≡Prop (λ _ → squash₁) (ua e)

  -- The whole space of grown charts with one observed address is
  -- equivalent to the space of unmarked old charts, including all
  -- higher identifications. This covers every small discrete A.
  marked-successor : Marked ≃ Chart A
  marked-successor = isoToEquiv (iso remove add remove-add add-remove)

  add-point : Chart A ≃ Marked
  add-point = isoToEquiv (iso add remove add-remove remove-add)

  Remaining : Marked → Type₀
  Remaining (I , m) = Port.Other (fst I) m

  -- Choosing a second, distinct address uniformly on the enlarged
  -- chart is exactly choosing an unmarked address on the original.
  remaining-choice : ((I : Chart A) → fst I) ≃ ((z : Marked) → Remaining z)
  remaining-choice = equivΠ {B = fst} {B' = Remaining} add-point (λ I → complement)

module Three where
  module G = Grow Bool _≟_
  new = G.add Port.standard

  -- After the reply fiber grows to three, even the space of clocks
  -- preserving the observed new address has two elements.
  residual-clocks : (new ≡ new) ≃ Bool
  residual-clocks = invEquiv (congEquiv {x = Port.standard} {y = Port.standard} G.add-point) ∙ₑ Clock.two-classes

  no-uniform-other : ((z : G.Marked) → G.Remaining z) → ⊥
  no-uniform-other pick = Port.no-default (invEq G.remaining-choice pick)

  Old = Σ Port.TwoPort Port.Address

  before-growth : (z : Old) → isContr (Port.Other (fst (fst z)) (snd z))
  before-growth (I , x) = Port.unique-reply I x

  after-growth : (z : G.Marked) → ∥ G.Remaining z ∥₁
  after-growth z = Trunc.map (λ e → fst e false) (snd (G.remove z))

  -- Embed each old observation at the corresponding old address, as
  -- distinct from the newly introduced address.
  embed : Old → G.Marked
  embed (I , x) = fst (G.add I) , just x

  -- An arbitrary old predicate always admits an extension if we may
  -- choose the new meaning. The whole space of such choices includes
  -- a family over the residual chart, based at the old evidence type.
  module Extension {ℓ} (Y : Type ℓ) (old : Old → Y) where
    center = fst Descent.marked-contractible
    base = G.remove (embed center)
    Ext = Σ[ q ∈ (G.Marked → Y) ] ((x : Old) → q (embed x) ≡ old x)
    Based = Σ[ reading ∈ (Port.TwoPort → Y) ] (reading base ≡ old center)

    classify : Ext ≃ Based
    classify = Σ-cong-equiv-snd (λ q → Π-contractDom {B = λ x → q (embed x) ≡ old x} Descent.marked-contractible)
      ∙ₑ invEquiv (Σ-cong-equiv-fst {B = λ q → q (embed center) ≡ old center} (preCompEquiv G.marked-successor))

    constant-extension : Ext
    constant-extension = invEq classify ((λ _ → old center) , refl)
