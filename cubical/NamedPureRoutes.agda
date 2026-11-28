{-# OPTIONS --cubical --safe --guardedness #-}
module NamedPureRoutes where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
import DependentSyntax
import PureConversionForms

module Present {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) where
  open DependentSyntax.Language X F
  private variable
    D G H : Type ℓ

  -- A substitution stack remembers every syntactic scope where a rule
  -- could fire. Its semantic index is the composite action on environments.
  data Stack : (D G : Type ℓ) → (D → G) → Type (ℓ-suc ℓ) where
    here : Stack G G (λ z → z)
    push : {s : D → G} {r : H → D} → Stack D G s → Sub H D r → Stack H G (λ h → s (r h))

  act : {s : D → G} {A : Fam G} {u : Section A} (k : Stack D G s) →
    Tm G A u → Tm D (λ d → A (s d)) (λ d → u (s d))
  act here a = a
  act (push k σ) a = inst (act k a) σ

  lift-rule : {s : D → G} {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v}
    (k : Stack D G s) → Conv G a b → Conv D (act k a) (act k b)
  lift-rule here e = e
  lift-rule (push k σ) e = reindexConv σ (lift-rule k e)

  -- Name each old derivation and require its name to have the groupoid
  -- action of that derivation. The same three boundary laws hold under
  -- arbitrarily many substitutions. Distinct computation sites have no
  -- additional identification among these constructors.
  data Routes {D : Type ℓ} : Fam D → Type (ℓ-suc ℓ) where
    term : {B : Fam D} {v : Section B} → Tm D B v → Routes B
    arc : {B : Fam D} {v w : Section B} {a : Tm D B v} {b : Tm D B w} →
      Conv D a b → term a ≡ term b
    unit-cell : {s : D → G} {A : Fam G} {u : Section A} (k : Stack D G s)
      (a : Tm G A u) → arc (lift-rule k (same a)) ≡ refl
    inv-cell : {s : D → G} {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v}
      (k : Stack D G s) (e : Conv G a b) → arc (lift-rule k (inverse e)) ≡ sym (arc (lift-rule k e))
    seq-cell : {s : D → G} {A : Fam G} {u v w : Section A}
      {a : Tm G A u} {b : Tm G A v} {c : Tm G A w}
      (k : Stack D G s) (e : Conv G a b) (f : Conv G b c) →
      Square (arc (lift-rule k e)) (arc (lift-rule k (through e f))) refl (arc (lift-rule k f))

  reindex : {B : Fam D} {r : H → D} (σ : Sub H D r) → Routes B → Routes (λ h → B (r h))
  reindex σ (term a) = term (inst a σ)
  reindex σ (arc e i) = arc (reindexConv σ e) i
  reindex σ (unit-cell k a i j) = unit-cell (push k σ) a i j
  reindex σ (inv-cell k e i j) = inv-cell (push k σ) e i j
  reindex σ (seq-cell k e f i j) = seq-cell (push k σ) e f i j

  private
    unit-sound : {s : D → G} {A : Fam G} {u : Section A} (k : Stack D G s) (a : Tm G A u)
      (d : D) → sound (lift-rule k (same a)) d ≡ refl
    unit-sound here a g = refl
    unit-sound (push {r = r} k σ) a d = unit-sound k a (r d)

    inv-sound : {s : D → G} {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v}
      (k : Stack D G s) (e : Conv G a b) (d : D) →
      sound (lift-rule k (inverse e)) d ≡ sym (sound (lift-rule k e) d)
    inv-sound here e g = refl
    inv-sound (push {r = r} k σ) e d = inv-sound k e (r d)

    seq-sound : {s : D → G} {A : Fam G} {u v w : Section A}
      {a : Tm G A u} {b : Tm G A v} {c : Tm G A w}
      (k : Stack D G s) (e : Conv G a b) (f : Conv G b c) (d : D) →
      Square (sound (lift-rule k e) d) (sound (lift-rule k (through e f)) d)
             refl (sound (lift-rule k f) d)
    seq-sound here e f g = compPath-filler (sound e g) (sound f g)
    seq-sound (push {r = r} k σ) e f d = seq-sound k e f (r d)

  evaluate : {A : Fam D} (d : D) → Routes A → A d
  evaluate d (term a) = meaning a d
  evaluate d (arc e i) = sound e d i
  evaluate d (unit-cell k a i j) = unit-sound k a d i j
  evaluate d (inv-cell k e i j) = inv-sound k e d i j
  evaluate d (seq-cell k e f i j) = seq-sound k e f d i j

  recover : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v}
    (e : Conv G a b) (g : G) → cong (evaluate g) (arc e) ≡ sound e g
  recover e g = refl

  evaluate-reindex : {A : Fam G} {s : D → G} (σ : Sub D G s) (d : D) (z : Routes A) →
    evaluate d (reindex σ z) ≡ evaluate (s d) z
  evaluate-reindex σ d (term a) = refl
  evaluate-reindex σ d (arc e i) = refl
  evaluate-reindex σ d (unit-cell k a i j) = refl
  evaluate-reindex σ d (inv-cell k e i j) = refl
  evaluate-reindex σ d (seq-cell k e f i j) = refl

  compose-arc : {s : D → G} {A : Fam G} {u v w : Section A}
    {a : Tm G A u} {b : Tm G A v} {c : Tm G A w}
    (k : Stack D G s) (e : Conv G a b) (f : Conv G b c) →
    arc (lift-rule k (through e f)) ≡ arc (lift-rule k e) ∙ arc (lift-rule k f)
  compose-arc k e f = lUnit _ ∙ Square→compPath (seq-cell k e f)

  module Basis = PureConversionForms.Present X F

  include-generators : {A : Fam G} → Basis.Form A → Routes A
  include-generators (Basis.node a) = term a
  include-generators (Basis.edge e h i) = arc e i

  same-observation : {A : Fam G} (g : G) (z : Basis.Form A) →
    evaluate g (include-generators z) ≡ Basis.observe g z
  same-observation g (Basis.node a) = refl
  same-observation g (Basis.edge e h i) = refl

  include-reindex : {A : Fam G} {s : D → G} (σ : Sub D G s) (z : Basis.Form A) →
    reindex σ (include-generators z) ≡ include-generators (Basis.change σ z)
  include-reindex σ (Basis.node a) = refl
  include-reindex σ (Basis.edge e h i) = refl

  -- A dependent consumer supplies an image of each vertex, each named
  -- path and the three structural squares over their prescribed boundaries.
  record Methods {j : Level} {D : Type ℓ} (Y : {B : Fam D} → Routes B → Type j)
    : Type (ℓ-max (ℓ-suc ℓ) j) where
    field
      point : {B : Fam D} {v : Section B} (a : Tm D B v) → Y (term a)
      line : {B : Fam D} {v w : Section B} {a : Tm D B v} {b : Tm D B w}
        (e : Conv D a b) → PathP (λ i → Y (arc e i)) (point a) (point b)
      unit-square : {s : D → G} {A : Fam G} {u : Section A} (k : Stack D G s) (a : Tm G A u) →
        SquareP (λ i j → Y (unit-cell k a i j)) (line (lift-rule k (same a))) refl refl refl
      inverse-square : {s : D → G} {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v}
        (k : Stack D G s) (e : Conv G a b) →
        SquareP (λ i j → Y (inv-cell k e i j))
          (line (lift-rule k (inverse e))) (λ i → line (lift-rule k e) (~ i)) refl refl
      composition-square : {s : D → G} {A : Fam G} {u v w : Section A}
        {a : Tm G A u} {b : Tm G A v} {c : Tm G A w}
        (k : Stack D G s) (e : Conv G a b) (f : Conv G b c) →
        SquareP (λ i j → Y (seq-cell k e f i j))
          (line (lift-rule k e)) (line (lift-rule k (through e f))) refl (line (lift-rule k f))
  open Methods

  eliminate : ∀ {j} {Y : {A : Fam G} → Routes A → Type j} →
    Methods Y → {A : Fam G} (z : Routes A) → Y z
  eliminate m (term a) = point m a
  eliminate m (arc e i) = line m e i
  eliminate m (unit-cell k a i j) = unit-square m k a i j
  eliminate m (inv-cell k e i j) = inverse-square m k e i j
  eliminate m (seq-cell k e f i j) = composition-square m k e f i j

  inspect : ∀ {j} {Y : {A : Fam G} → Routes A → Type j} →
    ({A : Fam G} (z : Routes A) → Y z) → Methods Y
  point (inspect f) a = f (term a)
  line (inspect f) e i = f (arc e i)
  unit-square (inspect f) k a i j = f (unit-cell k a i j)
  inverse-square (inspect f) k e i j = f (inv-cell k e i j)
  composition-square (inspect f) k e e′ i j = f (seq-cell k e e′ i j)

  private
    section-η : ∀ {j} {Y : {A : Fam G} → Routes A → Type j}
      (f : {A : Fam G} (z : Routes A) → Y z) → (λ {A} → eliminate (inspect f) {A}) ≡ f
    section-η f j (term a) = f (term a)
    section-η f j (arc e i) = f (arc e i)
    section-η f k (unit-cell s a i j) = f (unit-cell s a i j)
    section-η f k (inv-cell s e i j) = f (inv-cell s e i j)
    section-η f k (seq-cell s e e′ i j) = f (seq-cell s e e′ i j)

  sections : ∀ {j} (Y : {A : Fam G} → Routes A → Type j) →
    ({A : Fam G} (z : Routes A) → Y z) ≃ Methods Y
  sections Y = isoToEquiv (iso inspect (λ m → λ {A} → eliminate m {A}) (λ _ → refl) section-η)
