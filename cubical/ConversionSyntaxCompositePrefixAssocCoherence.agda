{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxCompositePrefixAssocCoherence where

open import Cubical.Foundations.Prelude using
  (Type; Σ-syntax; _,_; fst; snd; _≡_; refl; sym; _∙_; PathP; subst)
open import Cubical.Foundations.Equiv using (_≃_; equivCtr; equivCtrPath)

-- The flat archive may contain selected intermediate traces, paths in
-- their reply fibers, and continuation-comparison witnesses.
module Over {ℓ} (Flat : Type ℓ) where
  Anchored : ∀ {a} {A : Type a} → A ≃ Flat → Flat → Type _
  Anchored {A = A} e h = Σ[ x ∈ A ] (e .fst x ≡ h)

  change : ∀ {a b} {A : Type a} {B : Type b} → A ≃ Flat → B ≃ Flat → A → B
  change e f x = equivCtr f (e .fst x) .fst

  -- Preserve the displayed path to the *starting* flat archive as every
  -- intermediate representation is decoded and re-encoded.
  step : ∀ {a b} {A : Type a} {B : Type b} (e : A ≃ Flat) (f : B ≃ Flat) {h} →
         Anchored e h → Anchored f h
  step e f (x , p) = change e f x , equivCtr f (e .fst x) .snd ∙ p

  compare : ∀ {a} {A : Type a} (e : A ≃ Flat) {h} (u v : Anchored e h) → u ≡ v
  compare e {h} u v = sym (equivCtrPath e h u) ∙ equivCtrPath e h v

  -- The upper route crosses A → B → D → E. The lower route crosses
  -- A → C → E. Each vertex has its own universe and its own flattening.
  module Pentagon {a b c d e} {A : Type a} {B : Type b} {C : Type c} {D : Type d} {E : Type e}
           (a₀ : A ≃ Flat) (b₀ : B ≃ Flat) (c₀ : C ≃ Flat) (d₀ : D ≃ Flat) (e₀ : E ≃ Flat) where
    long short : (x : A) → Anchored e₀ (a₀ .fst x)
    long x = step d₀ e₀ (step b₀ d₀ (step a₀ b₀ (x , refl)))
    short x = step c₀ e₀ (step a₀ c₀ (x , refl))

    coherence : (x : A) → long x ≡ short x
    coherence x = compare e₀ (long x) (short x)

    -- The square includes the higher path between the two receipts
    -- explaining their agreement with the original archive.
    flatten-square : (x : A) →
      PathP (λ i → e₀ .fst (coherence x i .fst) ≡ a₀ .fst x) (long x .snd) (short x .snd)
    flatten-square x i = coherence x i .snd

    -- An observation can depend on *any* component of the flat archive.
    -- Pull it back along each route's entire evidence of reconstruction.
    observation : ∀ {u} (Q : Flat → Type u) (x : A) (v : Q (a₀ .fst x)) →
      PathP (λ i → Q (e₀ .fst (coherence x i .fst)))
        (subst Q (sym (long x .snd)) v) (subst Q (sym (short x .snd)) v)
    observation Q x v i = subst Q (sym (coherence x i .snd)) v
