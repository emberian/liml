{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedRelationBase where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; true; false)
import ReflectedCalculus

module Over {ℓ : Level} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module S = ReflectedCalculus.Syntax Atom Edge

  record Ground (m : Level) : Type (ℓ-max ℓ (ℓ-suc m)) where
    field
      World : Type m
      Ticket : World → Type m
      policy : World → World → World
      point : Atom → World
      edge : ∀ a b → Edge a b → point a ≡ point b

  module Sem {m} (G : Ground m) = S.Model (Ground.World G) (Ground.Ticket G)
    (Ground.policy G) (Ground.point G) (Ground.edge G)

  -- A related warrant is authored at the related policy key. The proof
  -- supplied for an edge specifies how its endpoint witnesses vary.
  record GroundRel {m n : Level} (L : Ground m) (R : Ground n) (r : Level)
      : Type (ℓ-max (ℓ-max ℓ m) (ℓ-max n (ℓ-suc r))) where
    private module L = Ground L
    private module R = Ground R
    field
      WorldR : L.World → R.World → Type r
      TicketR : ∀ {x y} → WorldR x y → L.Ticket x → R.Ticket y → Type r
      policyR : ∀ {x y q t} → WorldR x y → WorldR q t → WorldR (L.policy x q) (R.policy y t)
      pointR : ∀ a → WorldR (L.point a) (R.point a)
      edgeR : ∀ a b (e : Edge a b) → PathP (λ i → WorldR (L.edge a b e i) (R.edge a b e i))
                  (pointR a) (pointR b)

-- A Boolean discriminator computes simultaneously on both sides. The two
-- constructors force the interpreters to choose corresponding branches.
data Bits : Bool → Bool → Type₀ where
  ttR : Bits true true
  ffR : Bits false false

sameBit : ∀ {b c} → Bits b c → b ≡ c
sameBit ttR = refl
sameBit ffR = refl
