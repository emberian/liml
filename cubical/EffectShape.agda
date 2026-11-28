{-# OPTIONS --cubical --safe --guardedness #-}
module EffectShape where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import ResidentProtocol as RP

-- Separate the protocol that is run from the value returned on each of
-- its possible completed histories. Commands, answer types and successor
-- worlds may all have higher paths. A blocked call still has a shape.
module For {w c r : Level} (S : RP.Signature w c r) where
  module P = RP.Protocol S
  open RP.Signature S
  level = ℓ-max w (ℓ-max c r)

  data Shape (x : P.World) : Type level where
    leaf : Shape x
    node : (o : P.Command x) → ((v : P.Answer x o) → Shape (P.next x o v)) → Shape x

  Plays : ∀ {x} → Shape x → Type r
  Plays leaf = Unit*
  Plays {x} (node o k) = Σ[ v ∈ P.Answer x o ] Plays (k v)

  End : ∀ {x} (s : Shape x) → Plays s → P.World
  End {x} leaf _ = x
  End (node o k) (v , ρ) = End (k v) ρ

  Marks : ∀ {a} (A : P.World → Type a) {x} → Shape x → Type (ℓ-max r a)
  Marks A s = (ρ : Plays s) → A (End s ρ)

  D : ∀ {a} → (P.World → Type a) → P.World → Type (ℓ-max level a)
  D A x = Σ (Shape x) (Marks A)

  family : ∀ {a} {A : P.World → Type a} {x} (o : P.Command x)
    → ((v : P.Answer x o) → D A (P.next x o v)) → D A x
  family o k = node o (λ v → fst (k v)) , λ ρ → snd (k (fst ρ)) (snd ρ)

  readback : ∀ {a} {A : P.World → Type a} {x} → P.Program A x → D A x
  readback (P.ret z) = leaf , λ _ → z
  readback {A = A} (P.call o k) = family {A = A} o (λ v → readback (k v))

  build : ∀ {a} {A : P.World → Type a} {x} (s : Shape x) → Marks A s → P.Program A x
  build leaf f = P.ret (f tt*)
  build {A = A} (node o k) f = P.call o (λ v → build {A = A} (k v) (λ ρ → f (v , ρ)))

  unquote-tree : ∀ {a} {A : P.World → Type a} {x} → D A x → P.Program A x
  unquote-tree {A = A} (s , f) = build {A = A} s f

  rebuild : ∀ {a} {A : P.World → Type a} {x} (p : P.Program A x)
          → unquote-tree {A = A} (readback p) ≡ p
  rebuild (P.ret z) = refl
  rebuild (P.call o k) i = P.call o (λ v → rebuild (k v) i)

  restore : ∀ {a} {A : P.World → Type a} {x} (s : Shape x) (f : Marks A s)
          → readback (build {A = A} s f) ≡ (s , f)
  restore leaf f i = leaf , (λ { tt* → f tt* })
  restore {A = A} (node o k) f i = family {A = A} o (λ v → restore {A = A} (k v) (λ ρ → f (v , ρ)) i)

  exact : ∀ {a} {A : P.World → Type a} {x} → P.Program A x ≃ D A x
  exact {A = A} = isoToEquiv (iso readback (unquote-tree {A = A}) (λ { (s , f) → restore {A = A} s f }) rebuild)

  mapP : ∀ {a b} {A : P.World → Type a} {B : P.World → Type b} →
         ((z : P.World) → A z → B z) → ∀ {x} → P.Program A x → P.Program B x
  mapP h p = P.bind p (λ z v → P.ret (h z v))

  mapD : ∀ {a b} {A : P.World → Type a} {B : P.World → Type b} →
         ((z : P.World) → A z → B z) → ∀ {x} → D A x → D B x
  mapD h (s , f) = s , (λ ρ → h (End s ρ) (f ρ))

  natural : ∀ {a b} {A : P.World → Type a} {B : P.World → Type b}
            (h : (z : P.World) → A z → B z) {x} (p : P.Program A x) →
            readback (mapP h p) ≡ mapD h (readback p)
  natural h (P.ret z) = refl
  natural {B = B} h (P.call o k) i = family {A = B} o (λ v → natural h (k v) i)
