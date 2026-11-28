{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionWitnessHistory where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
import DependentSyntax
import ConversionWitness
import PureLayer

module Reify {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) where
  open DependentSyntax.Language X F
  open ConversionWitness.Reify X F

  module Observe where
    open import Cubical.Data.Bool.Base using (Bool; true; false)
    open import Cubical.Data.Bool.Properties using (true≢false)
    open import Cubical.Data.Empty.Base using (⊥)
    open PureLayer.Presentation X F using (Sort; Shape; tmS; node-inst; unroll)

    private
      reindexed? : {s : Sort} → Shape s → Bool
      reindexed? node-inst = true
      reindexed? _ = false

    -- Identity reindexing acts by exactly the same clock path, but a source
    -- inspector sees the explicit inst in the proof sent by the producer.
    identity-reindex-visible : {G : Type ℓ} {A : Fam G} {u : Section A}
                               (a : Tm G A u) →
      program (Rules.reindexD G ident (Rules.reflD G a)) ≡ program (Rules.reflD G a) → ⊥
    identity-reindex-visible {G = G} {u = u} a h =
      true≢false (cong (λ t → reindexed? (fst (unroll {s = sort} t))) h)
      where sort = tmS G (λ g → u g ≡ u g) (λ _ → refl)

    reflected-reindex-visible : {G : Type ℓ} {A : Fam G} {u : Section A}
                                (a : Tm G A u) →
      reflect (reindexConv ident (same a)) ≡ reflect (same a) → ⊥
    reflected-reindex-visible = identity-reindex-visible

  coercion-computes : {G : Type ℓ} {A : Fam G} {B : Fam (Σ G A)} {u : Section A}
                      {w : (g : G) → B (g , u g)} (bT : Ty (Σ G A) B) (a : Tm G A u)
                      (v : Tm G (λ g → B (g , u g)) w) →
    reflect (betaCoe bT a v) ≡ program (Rules.betaCoeD G bT a v)
  coercion-computes bT a v = refl

  -- At a primitive computation whose semantic step is reflexivity, the
  -- structural compiler returns the very same source proof as pathRefl,
  -- up to a path of typed programs. The homotopy h is explicit: it may
  -- itself change what dependent observers of the proof receive.
  module ReflexivePrimitive {G : Type ℓ} {A : Fam G} {u : Section A}
                            {a b : Tm G A u} (r : PrimitiveRule G a b) where
    private
      Proof = (g : G) → u g ≡ u g
      Tree : Proof → Type (ℓ-suc ℓ)
      Tree p = Tm G (λ g → u g ≡ u g) p
      contract : (p : Proof) → Tree p
      contract p = transport (λ i → Tm G (λ g → p g (~ i) ≡ u g)
                                        (λ g j → p g ((~ i) ∨ j))) (pathRefl b)

    computes : (h : rule-sound r ≡ (λ _ → refl)) →
               PathP (λ i → Tree (h i)) (reflect (computeRule r)) (pathRefl b)
    computes h i = hcomp (λ j → λ { (i = i0) → contract (rule-sound r)
                                   ; (i = i1) → transportRefl (pathRefl b) j })
                          (contract (h i))
