{-# OPTIONS --cubical --safe --guardedness #-}
module PureConversionChains where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.GroupoidLaws using (assoc; rUnit; lUnit; symDistr)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.Bool.Base using (Bool; true; false)
import PureForwardSteps
import DependentSyntax

-- An ordinary indexed graph keeps the intermediate vertex explicit. Packing
-- the section with its derivation below also avoids repeated inference of a
-- hidden semantic index at every vertex of a long path.
module Graph where
  data Sign {j k} {V : Type j} (R : V → V → Type k) : V → V → Type (ℓ-max j k) where
    forward : ∀ {a b} → R a b → Sign R a b
    backward : ∀ {a b} → R a b → Sign R b a

  data Walk {j k} {V : Type j} (R : V → V → Type k) : V → V → Type (ℓ-max j k) where
    nil : ∀ {a} → Walk R a a
    _▹_ : ∀ {a b c} → Sign R a b → Walk R b c → Walk R a c
  infixr 5 _▹_

  module _ {j k} {V : Type j} {R : V → V → Type k} where
    append : ∀ {x y z} → Walk R x y → Walk R y z → Walk R x z
    append nil ys = ys
    append (e ▹ xs) ys = e ▹ append xs ys

    invert : ∀ {x y} → Sign R x y → Sign R y x
    invert (forward e) = backward e
    invert (backward e) = forward e

    reverseOnto : ∀ {x y z} → Walk R x y → Walk R x z → Walk R y z
    reverseOnto nil ys = ys
    reverseOnto (e ▹ xs) ys = reverseOnto xs (invert e ▹ ys)

    mapped : ∀ {j′ k′} {W : Type j′} {S : W → W → Type k′} (f : V → W)
      → (∀ {x y} → Sign R x y → Sign S (f x) (f y)) → ∀ {x y} → Walk R x y → Walk S (f x) (f y)
    mapped f m nil = nil
    mapped f m (e ▹ xs) = m e ▹ mapped f m xs

    foldWalk : ∀ {k′} (T : V → V → Type k′) → (∀ {x} → T x x)
      → (∀ {x y z} → Sign R x y → T y z → T x z) → ∀ {x y} → Walk R x y → T x y
    foldWalk T n c nil = n
    foldWalk T n c (e ▹ xs) = c e (foldWalk T n c xs)


-- A normal form for witnesses of the generated conversion relation. The
-- endpoints are actual syntax. Every nonstructural rule retains its operands,
-- every step remembers where it was reindexed, and inverses sit at the leaves.
module Normalization {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) where
  module Source = PureForwardSteps.Forward X F
  open Graph public
  open DependentSyntax.Language X F

  private variable
    G D : Type ℓ

  -- An edge is one source rule under an arbitrary stack of reindexings.
  Seen : Bool → Type₀
  Seen true = Unit
  Seen false = ⊥

  Atomic : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} → Conv G a b → Type₀
  Atomic e = Seen (Source.forward e)

  record Edge (G : Type ℓ) {A : Fam G} {u v : Section A} (a : Tm G A u) (b : Tm G A v) : Type (ℓ-suc ℓ) where
    constructor rule
    field
      derivation : Conv G a b
      atomic : Atomic derivation

  under : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} {s : D → G}
          (σ : Sub D G s) → Edge G a b → Edge D (inst a σ) (inst b σ)
  under σ (rule e p) = rule (reindexConv σ e) p

  Node : (G : Type ℓ) → Fam G → Type (ℓ-suc ℓ)
  Node G A = Σ[ u ∈ Section A ] Tm G A u

  Relation : {G : Type ℓ} {A : Fam G} → Node G A → Node G A → Type (ℓ-suc ℓ)
  Relation {G} x y = Edge G (snd x) (snd y)

  Signed Chain : (G : Type ℓ) {A : Fam G} {u v : Section A} → Tm G A u → Tm G A v → Type (ℓ-suc ℓ)
  Signed G a b = Sign (Relation {G}) (_ , a) (_ , b)
  Chain G a b = Walk (Relation {G}) (_ , a) (_ , b)

  single : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} → Signed G a b → Chain G a b
  single e = e ▹ nil

  _++_ : {A : Fam G} {u v w : Section A} {a : Tm G A u} {b : Tm G A v} {c : Tm G A w} → Chain G a b → Chain G b c → Chain G a c
  _++_ = append
  infixr 4 _++_

  flip-step : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} → Signed G a b → Signed G b a
  flip-step = invert

  -- Accumulator reversal visits a nested inversion's chain once.
  rev-onto : {A : Fam G} {u v w : Section A} {a : Tm G A u} {b : Tm G A v} {c : Tm G A w} → Chain G a b → Chain G a c → Chain G b c
  rev-onto = reverseOnto

  map-step : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} → {s : D → G} (σ : Sub D G s) → Signed G a b → Signed D (inst a σ) (inst b σ)
  map-step σ (forward e) = forward (under σ e)
  map-step σ (backward e) = backward (under σ e)

  map-chain : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} → {s : D → G} (σ : Sub D G s) → Chain G a b → Chain D (inst a σ) (inst b σ)
  map-chain {G = G} {A = A} σ = mapped (λ (x : Node G A) → _ , inst (snd x) σ) (map-step σ)

  quote-edge : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} → Edge G a b → Conv G a b
  quote-edge = Edge.derivation

  quote-step : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} → Signed G a b → Conv G a b
  quote-step (forward e) = quote-edge e
  quote-step (backward e) = inverse (quote-edge e)

  readback : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} → Chain G a b → Conv G a b
  readback {G = G} {A = A} = foldWalk (λ (x y : Node G A) → Conv G (snd x) (snd y))
    (λ {x} → same (snd x)) (λ e xs → through (quote-step e) xs)
