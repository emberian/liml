{-# OPTIONS --cubical --safe --guardedness #-}
module PureConversionInduction where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Data.Unit.Base using (tt)
import DependentSyntax
import PureConversionChains

module Fold {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) where
  open DependentSyntax.Language X F
  open PureConversionChains.Normalization X F using (Atomic)
  private variable G D : Type ℓ

  Motive : Type (ℓ-suc (ℓ-suc ℓ))
  Motive = ∀ {G : Type ℓ} {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} → Conv G a b → Type (ℓ-suc ℓ)

  record Algebra (P : Motive) : Type (ℓ-suc ℓ) where
    field
      unit-case : ∀ {G : Type ℓ} {A : Fam G} {u : Section A} (a : Tm G A u) → P (same a)
      inv-case : ∀ {G : Type ℓ} {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v}
        (e : Conv G a b) → P e → P (inverse e)
      seq-case : ∀ {G : Type ℓ} {A : Fam G} {u v w : Section A} {a : Tm G A u} {b : Tm G A v} {c : Tm G A w}
        (e : Conv G a b) (f : Conv G b c) → P e → P f → P (through e f)
      sub-case : ∀ {D G : Type ℓ} {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} {s : D → G}
        (σ : Sub D G s) (e : Conv G a b) → P e → P (reindexConv σ e)
      primitive-case : ∀ {G : Type ℓ} {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v}
        (e : Conv G a b) → Atomic e → P e

  module _ {P : Motive} (alg : Algebra P) where
    open Algebra alg
    lifted : ConvTree.Motive (ℓ-suc ℓ)
    lifted {G , A} {u , a} {v , b} e = P e

    adapter : ConvTree.Algebra lifted
    ConvTree.Algebra.unit-case adapter {G , A} (u , a) = unit-case a
    ConvTree.Algebra.inv-case adapter {G , A} {u , a} {v , b} e p = inv-case e p
    ConvTree.Algebra.seq-case adapter {G , A} {u , a} {v , b} {w , c} e f p q = seq-case e f p q
    ConvTree.Algebra.sub-case adapter {G , A} {u , a} {v , b} (D , s , σ) e p = sub-case σ e p
    ConvTree.Algebra.primitive-case adapter {G , A} {u , a} {v , b} r = primitive-case (computeRule r) tt

    fold : ∀ {G : Type ℓ} {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} (e : Conv G a b) → P e
    fold = ConvTree.fold adapter
