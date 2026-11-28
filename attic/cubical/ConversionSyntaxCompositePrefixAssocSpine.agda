{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxCompositePrefixAssocSpine where

open import Cubical.Foundations.Prelude using (Type; ℓ-max; Σ-syntax; _,_; fst; snd; refl)
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; _∙ₑ_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-snd; ≃-×)
import ConversionSyntaxCompositePrefixAssocCoherence as Paths

module Archives {o h l} (Object : Type o) (Cut : Object → Type h)
  (Link : Object → Object → Type l)
  (Witness : ∀ {X Y} → Link X Y → Cut X → Cut Y → Type h)
  (compose : ∀ {X Y Z} → Link X Y → Link Y Z → Link X Z)
  (factor : ∀ {X Y Z} (f : Link X Y) (g : Link Y Z) (α : Cut X) (γ : Cut Z) →
     Witness (compose f g) α γ ≃ (Σ[ β ∈ Cut Y ] (Witness f α β × Witness g β γ))) where

  -- A spine keeps every intermediate stage in order. Its witness is a
  -- telescope of chosen captures and their individual compatibility proofs.
  infixl 6 _▻_
  data Spine : Object → Object → Type (ℓ-max o l) where
    single : ∀ {X Y} → Link X Y → Spine X Y
    _▻_ : ∀ {X Y Z} → Spine X Y → Link Y Z → Spine X Z

  Flat : ∀ {X Y} → Spine X Y → Cut X → Cut Y → Type h
  Flat (single f) α β = Witness f α β
  Flat (_▻_ {Y = Y} p f) α γ = Σ[ β ∈ Cut Y ] (Flat p α β × Witness f β γ)

  append : ∀ {X Y Z} → Spine X Y → Spine Y Z → Spine X Z
  append p (single g) = p ▻ g
  append p (q ▻ g) = append p q ▻ g

  -- Reordering nested dependent pairs preserves witnesses living over the
  -- *same* cut. This works even when each such witness has higher paths.
  private
    shuffle : ∀ {B C : Type h} {P : B → Type h} {Q : B → C → Type h} {R : C → Type h} →
      (Σ[ b ∈ B ] (P b × (Σ[ c ∈ C ] (Q b c × R c)))) ≃
      (Σ[ c ∈ C ] ((Σ[ b ∈ B ] (P b × Q b c)) × R c))
    shuffle = isoToEquiv (iso
      (λ { (b , p , c , q , r) → c , (b , p , q) , r })
      (λ { (c , (b , p , q) , r) → b , p , c , q , r })
      (λ _ → refl) (λ _ → refl))

  glue : ∀ {X Y Z} (p : Spine X Y) (q : Spine Y Z) (α : Cut X) (ε : Cut Z) →
       (Σ[ β ∈ Cut Y ] (Flat p α β × Flat q β ε)) ≃ Flat (append p q) α ε
  glue p (single f) α ε = idEquiv _
  glue p (q ▻ f) α ε = shuffle ∙ₑ
    Σ-cong-equiv-snd (λ δ → ≃-× (glue p q α δ) (idEquiv (Witness f δ ε)))

  infixr 5 _◇_
  data Tree : Object → Object → Type (ℓ-max o l) where
    leaf : ∀ {X Y} → Link X Y → Tree X Y
    _◇_ : ∀ {X Y Z} → Tree X Y → Tree Y Z → Tree X Z

  contract : ∀ {X Y} → Tree X Y → Link X Y
  contract (leaf f) = f
  contract (p ◇ q) = compose (contract p) (contract q)

  linear : ∀ {X Y} → Tree X Y → Spine X Y
  linear (leaf f) = single f
  linear (p ◇ q) = append (linear p) (linear q)

  flatten : ∀ {X Y} (t : Tree X Y) (α : Cut X) (ε : Cut Y) →
            Witness (contract t) α ε ≃ Flat (linear t) α ε
  flatten (leaf f) α ε = idEquiv _
  flatten (p ◇ q) α ε = factor (contract p) (contract q) α ε ∙ₑ
    Σ-cong-equiv-snd (λ β → ≃-× (flatten p α β) (flatten q β ε)) ∙ₑ
    glue (linear p) (linear q) α ε

  module PointwisePentagon {W X Y Z U}
    (f : Link W X) (g : Link X Y) (h′ : Link Y Z) (k : Link Z U)
    (α : Cut W) (ε : Cut U) where
    a = ((leaf f ◇ leaf g) ◇ leaf h′) ◇ leaf k
    b = (leaf f ◇ (leaf g ◇ leaf h′)) ◇ leaf k
    c = (leaf f ◇ leaf g) ◇ (leaf h′ ◇ leaf k)
    d = leaf f ◇ ((leaf g ◇ leaf h′) ◇ leaf k)
    e = leaf f ◇ (leaf g ◇ (leaf h′ ◇ leaf k))

    -- All five trees flatten to this same telescope by computation.
    Archive = Flat (single f ▻ g ▻ h′ ▻ k) α ε
    open Paths.Over.Pentagon Archive (flatten a α ε) (flatten b α ε)
      (flatten c α ε) (flatten d α ε) (flatten e α ε) public
      using (long; short; coherence; flatten-square; observation)
