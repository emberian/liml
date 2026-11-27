{-# OPTIONS --cubical --safe --guardedness #-}
module LayerMaps where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; equivΠ; invEq; secEq; retEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Unit.Base using (tt*)
import PureLayer

module Maps {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) where
  open PureLayer.Presentation X F

  mapSlots : ∀ {a b} {R : Sort → Type a} {T : Sort → Type b}
    → ({s : Sort} → R s → T s) → (ss : List Sort) → Slots R ss → Slots T ss
  mapSlots f [] _ = tt*
  mapSlots {R = R} {T} f (s ∷ ss) (r , rs) =
    f {s} r , mapSlots {R = R} {T} f ss rs

  onLayer : ∀ {a b} {R : Sort → Type a} {T : Sort → Type b}
    → ({s : Sort} → R s → T s) → {s : Sort} → Layer R s → Layer T s
  onLayer {R = R} {T} f (op , rs) = op , mapSlots {R = R} {T} f (children op) rs

  module _ {a b c : Level} {R : Sort → Type a} {T : Sort → Type b} {U : Sort → Type c}
           (f : {s : Sort} → R s → T s) (g : {s : Sort} → T s → U s) where
    slots-compose : (ss : List Sort) (rs : Slots R ss) →
      mapSlots {R = T} {U} g ss (mapSlots {R = R} {T} f ss rs) ≡
      mapSlots {R = R} {U} (λ {s} r → g {s} (f {s} r)) ss rs
    slots-compose [] rs = refl
    slots-compose (s ∷ ss) (r , rs) i = g {s} (f {s} r) , slots-compose ss rs i

    layer-compose : {s : Sort} (u : Layer R s) →
      onLayer {R = T} {U} g (onLayer {R = R} {T} f u) ≡
      onLayer {R = R} {U} (λ {s} r → g {s} (f {s} r)) u
    layer-compose (op , rs) i = op , slots-compose (children op) rs i

  module _ {a : Level} {R : Sort → Type a} where
    slots-id : (ss : List Sort) (rs : Slots R ss) →
      mapSlots {R = R} {R} (λ r → r) ss rs ≡ rs
    slots-id [] tt* = refl
    slots-id (s ∷ ss) (r , rs) i = r , slots-id ss rs i

    layer-id : {s : Sort} (u : Layer R s) → onLayer {R = R} {R} (λ r → r) u ≡ u
    layer-id (op , rs) i = op , slots-id (children op) rs i

  -- Compare laws as types, hence also their higher witnesses. Reindexing
  -- the dependent product along the syntax-layer equivalence incorporates
  -- the necessary coherence of its inverse.
  node≃layer : ∀ {s : Sort} {z} {Z : Type z} (f : Syntax s → Z) (g : Layer Syntax s → Z)
    → ((t : Syntax s) → f t ≡ g (unroll {s} t)) ≃ ((u : Layer Syntax s) → f (roll u) ≡ g u)
  node≃layer {s} f g =
    equivΠ {B = λ t → f t ≡ g (unroll {s} t)} {B' = λ u → f (roll u) ≡ g u}
      (Syntax-layer s) (λ t → pathToEquiv (λ i → f (roll-unroll {s} t (~ i)) ≡ g (unroll {s} t)))

  module _ {m : Level} (R : Sort → Type m) (f : {s : Sort} → Syntax s → R s)
           (g : {s : Sort} → Layer Syntax s → R s) where
    NodeLaws : Type (ℓ-max (ℓ-suc ℓ) m)
    NodeLaws = {s : Sort} (t : Syntax s) → f {s} t ≡ g {s} (unroll {s} t)

    LayerLaws : Type (ℓ-max (ℓ-suc ℓ) m)
    LayerLaws = {s : Sort} (u : Layer Syntax s) → f {s} (roll u) ≡ g {s} u

    node-laws≃layer-laws : NodeLaws ≃ LayerLaws
    node-laws≃layer-laws = isoToEquiv (iso forward backward round-layer round-node)
      where
      each : (s : Sort) →
        ((t : Syntax s) → f {s} t ≡ g {s} (unroll {s} t)) ≃
        ((u : Layer Syntax s) → f {s} (roll u) ≡ g {s} u)
      each s = node≃layer {s} {Z = R s} (f {s}) (g {s})
      forward : NodeLaws → LayerLaws
      forward laws {s} = fst (each s) (laws {s})
      backward : LayerLaws → NodeLaws
      backward laws {s} = invEq (each s) (laws {s})
      round-layer : (law : LayerLaws) → Path LayerLaws (forward (backward law)) law
      round-layer law i {s} = secEq (each s) (law {s}) i
      round-node : (law : NodeLaws) → Path NodeLaws (backward (forward law)) law
      round-node law i {s} = retEq (each s) (law {s}) i
