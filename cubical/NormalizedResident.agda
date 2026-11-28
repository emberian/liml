{-# OPTIONS --cubical --safe --guardedness #-}
module NormalizedResident where

open import Cubical.Foundations.Prelude hiding (empty; Sub)
open import Cubical.Foundations.Equiv.Base using (_≃_)
import ResidualConversion as Residual
import ImageNormalization
import ReflectedCalculus

-- Normalize the endpoints of an arbitrary path between two authored
-- bodies. No property of the path (or of its higher paths) is assumed.
module Source {ℓ} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  module B = ImageNormalization.At X F gate
  module In {G : Type ℓ} (Γ : B.M.Con G) (x : G → X) (A : X → Type ℓ) where
    module P = B.P.Scope Γ x A
    module B₀ = B.Scope Γ x A
    module E = Residual.Images.Scope X F gate Γ x A
    module Normal (classifier : B₀.Classifier) where
      open B₀.Normalize classifier
      section : (a : P.Raw) → Authored a → P.node a ≡ P.node (nf a)
      section a cert = paths (normalization a cert)

      routes : {a b : P.Raw} → Authored a → Authored b →
        (P.node a ≡ P.node b) ≃ (P.node (nf a) ≡ P.node (nf b))
      routes {a} {b} u v = E.R.residual-equiv (section a u) (section b v)

      receipt : {a b : P.Raw} (u : Authored a) (v : Authored b)
        (p : P.node a ≡ P.node b) (g : G)
        (s : E.Receipt g (P.node a)) (t : E.Receipt g (P.node b)) →
        PathP (λ i → E.Receipt g (p i)) s t ≃
        PathP (λ i → E.Receipt g (fst (routes u v) p i))
          (subst (E.Receipt g) (section a u) s) (subst (E.Receipt g) (section b v) t)
      receipt {a} {b} u v p g = E.R.evidence-equiv (E.Receipt g) (section a u) (section b v) p

-- The reflected syntax lets a programmer shift between representatives
-- *inside* a typed request. A comparison of the raw and normalized
-- routes moves the complete clause in the same square.
module Requests {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module S = ReflectedCalculus.Syntax Atom Edge
  module At {Γ : S.Con} (x : S.Key Γ) (A : S.Ty (S.names Γ)) where
    module R = Residual.Routes {Z = S.Key Γ}
    Packet = S.Clause x A
    apply : ∀ {k} → Packet k → S.Cmd Γ x A
    apply = S.assemble

    square : ∀ {a a′ b b′} (l : a ≡ a′) (r : b ≡ b′) (p : a ≡ b)
             (u : Packet a) (v : Packet b) →
      PathP (λ j → Packet (p j)) u v ≃
      PathP (λ j → Packet (R.residual l r p j)) (subst Packet l u) (subst Packet r v)
    square = R.evidence-equiv Packet

    compiled-clause : ∀ {a a′ b b′} (l : a ≡ a′) (r : b ≡ b′)
      (p : a ≡ b) (u : Packet a) →
      apply (subst Packet (R.residual l r p) (subst Packet l u)) ≡
      apply (subst Packet r (subst Packet p u))
    compiled-clause l r p u = cong (apply {k = r i1}) (R.observe Packet l r p u)
