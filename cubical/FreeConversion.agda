{-# OPTIONS --cubical --safe --guardedness #-}
module FreeConversion where

open import Cubical.Foundations.Prelude using (Level; Type; ℓ-max; ℓ-suc; _≡_; refl; cong; cong₂; _∙_)

-- A single index selects both the object space and the reindexings out of
-- it. Reindexing can therefore change the object space of a derivation.
module Free {ℓ : Level} (I : Type ℓ) (O : I → Type ℓ)
  (R : (i : I) → O i → O i → Type ℓ)
  (S : I → Type ℓ) (target : (i : I) → S i → I)
  (pull : (i : I) (s : S i) → O i → O (target i s)) where

  data Deriv : (i : I) → O i → O i → Type ℓ where
    unit : ∀ {i} (x : O i) → Deriv i x x
    opp : ∀ {i x y} → Deriv i x y → Deriv i y x
    seq : ∀ {i x y z} → Deriv i x y → Deriv i y z → Deriv i x z
    atom : ∀ {i x y} → R i x y → Deriv i x y
    reindex : ∀ {i x y} (s : S i) → Deriv i x y →
      Deriv (target i s) (pull i s x) (pull i s y)

  Motive : (j : Level) → Type (ℓ-max ℓ (ℓ-suc j))
  Motive j = ∀ {i x y} → Deriv i x y → Type j

  record Algebra {j : Level} (P : Motive j) : Type (ℓ-max ℓ j) where
    field
      unit-case : ∀ {i} (x : O i) → P (unit x)
      inv-case : ∀ {i x y} (e : Deriv i x y) → P e → P (opp e)
      seq-case : ∀ {i x y z} (e : Deriv i x y) (f : Deriv i y z) →
        P e → P f → P (seq e f)
      primitive-case : ∀ {i x y} (r : R i x y) → P (atom r)
      sub-case : ∀ {i x y} (s : S i) (e : Deriv i x y) → P e → P (reindex s e)

  module _ {j : Level} {P : Motive j} (alg : Algebra P) where
    open Algebra alg

    fold : ∀ {i x y} (e : Deriv i x y) → P e
    fold (unit x) = unit-case x
    fold (opp e) = inv-case e (fold e)
    fold (seq e f) = seq-case e f (fold e) (fold f)
    fold (atom r) = primitive-case r
    fold (reindex s e) = sub-case s e (fold e)

    fold-unit : ∀ {i} (x : O i) → fold (unit x) ≡ unit-case x
    fold-unit x = refl

    fold-opp : ∀ {i x y} (e : Deriv i x y) → fold (opp e) ≡ inv-case e (fold e)
    fold-opp e = refl

    fold-seq : ∀ {i x y z} (e : Deriv i x y) (f : Deriv i y z) →
      fold (seq e f) ≡ seq-case e f (fold e) (fold f)
    fold-seq e f = refl

    fold-atom : ∀ {i x y} (r : R i x y) → fold (atom r) ≡ primitive-case r
    fold-atom r = refl

    fold-reindex : ∀ {i x y} (s : S i) (e : Deriv i x y) →
      fold (reindex s e) ≡ sub-case s e (fold e)
    fold-reindex s e = refl

    -- Pointwise uniqueness characterizes elimination independently of the
    -- representation of the motive. The required data are the five equations
    -- for a proposed interpreter of generated proofs.
    module _ (h : ∀ {i x y} (e : Deriv i x y) → P e)
      (h-unit : ∀ {i} (x : O i) → h (unit x) ≡ unit-case x)
      (h-opp : ∀ {i x y} (e : Deriv i x y) → h (opp e) ≡ inv-case e (h e))
      (h-seq : ∀ {i x y z} (e : Deriv i x y) (f : Deriv i y z) →
        h (seq e f) ≡ seq-case e f (h e) (h f))
      (h-atom : ∀ {i x y} (r : R i x y) → h (atom r) ≡ primitive-case r)
      (h-reindex : ∀ {i x y} (s : S i) (e : Deriv i x y) →
        h (reindex s e) ≡ sub-case s e (h e)) where

      fold-unique : ∀ {i x y} (e : Deriv i x y) → h e ≡ fold e
      fold-unique (unit x) = h-unit x
      fold-unique (opp e) = h-opp e ∙ cong (inv-case e) (fold-unique e)
      fold-unique (seq e f) = h-seq e f ∙
        cong₂ (seq-case e f) (fold-unique e) (fold-unique f)
      fold-unique (atom r) = h-atom r
      fold-unique (reindex s e) = h-reindex s e ∙ cong (sub-case s e) (fold-unique e)
