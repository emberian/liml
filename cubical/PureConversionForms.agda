{-# OPTIONS --cubical --safe --guardedness #-}
module PureConversionForms where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Path using (Square→compPath; compPathr-cancel)
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Empty.Base using (⊥)
import TwoPort as Port
import DependentSyntax
import PureForwardSteps

module Present {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) where
  open DependentSyntax.Language X F
  open PureForwardSteps.Forward X F using (forward)
  private variable
    D G : Type ℓ

  -- A vertex is an actual term of the displayed family. Its denotation can
  -- change across an edge. Only forward rule instances, including beneath
  -- reindexConv, generate edges. Inverses and composites use cubical paths.
  data Form {G : Type ℓ} (A : Fam G) : Type (ℓ-suc ℓ) where
    node : {u : Section A} → Tm G A u → Form A
    edge : {u v : Section A} {a : Tm G A u} {b : Tm G A v} (e : Conv G a b) →
           forward e ≡ true → node a ≡ node b

  record Methods {j : Level} {G : Type ℓ} {A : Fam G} (Y : Form A → Type j)
    : Type (ℓ-max (ℓ-suc ℓ) j) where
    field
      point : {u : Section A} (a : Tm G A u) → Y (node a)
      path : {u v : Section A} {a : Tm G A u} {b : Tm G A v}
        (e : Conv G a b) (f : forward e ≡ true) →
        PathP (λ i → Y (edge e f i)) (point a) (point b)
  open Methods

  eliminate : ∀ {j} {A : Fam G} {Y : Form A → Type j} →
    Methods Y → (z : Form A) → Y z
  eliminate m (node a) = point m a
  eliminate m (edge e f i) = path m e f i

  inspect : ∀ {j} {A : Fam G} {Y : Form A → Type j} →
    ((z : Form A) → Y z) → Methods Y
  point (inspect k) a = k (node a)
  path (inspect k) e f i = k (edge e f i)

  private
    η : ∀ {j} {A : Fam G} {Y : Form A → Type j}
      (k : (z : Form A) → Y z) → eliminate (inspect k) ≡ k
    η k j (node a) = k (node a)
    η k j (edge e f i) = k (edge e f i)

  sections : ∀ {j} {A : Fam G} (Y : Form A → Type j) →
    ((z : Form A) → Y z) ≃ Methods Y
  sections Y = isoToEquiv (iso inspect eliminate (λ _ → refl) η)

  change : {A : Fam G} {s : D → G} → Sub D G s → Form A → Form (λ d → A (s d))
  change σ (node a) = node (inst a σ)
  change σ (edge e f i) = edge (reindexConv σ e) f i


  observe : {A : Fam G} (g : G) → Form A → A g
  observe g (node a) = meaning a g
  observe g (edge e _ i) = sound e g i

  observe-change : {A : Fam G} {s : D → G} (σ : Sub D G s) (d : D) (z : Form A) →
    observe d (change σ z) ≡ observe (s d) z
  observe-change σ d (node a) = refl
  observe-change σ d (edge e f i) = refl

  -- The endpoints are vertices, so the change-of-context homotopy fixes
  -- them judgmentally. Its interior compares even non-generator paths.
  observe-change-path : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v}
    {s : D → G} (σ : Sub D G s) (d : D) (p : node a ≡ node b) →
    cong (observe d) (cong (change σ) p) ≡ cong (observe (s d)) p
  observe-change-path σ d p j i = observe-change σ d (p i) j


  -- A second interpretation records *where* an elementary contraction
  -- takes place. Running ident twice gives two parallel reductions: one
  -- fires at the root, the other beneath reindexing. Their semantic values
  -- agree, while this two-port clock observes the distinction in the route.
  private
    clock-cases : ConvTree.Algebra (λ _ → Port.standard ≡ Port.standard)
    ConvTree.Algebra.unit-case clock-cases _ = refl
    ConvTree.Algebra.inv-case clock-cases _ _ = refl
    ConvTree.Algebra.seq-case clock-cases _ _ _ _ = refl
    ConvTree.Algebra.primitive-case clock-cases _ = refl
    ConvTree.Algebra.sub-case clock-cases _ _ _ = Port.swap

    clock-edge : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} →
      Conv G a b → Port.standard ≡ Port.standard
    clock-edge = ConvTree.fold clock-cases

  site-clock : {A : Fam G} → Form A → Port.TwoPort
  site-clock (node _) = Port.standard
  site-clock (edge e _ i) = clock-edge e i

  distinct-sites : {A : Fam G} {u : Section A} (a : Tm G A u) →
    edge (instId (inst a ident)) refl ≡ edge (reindexConv ident (instId a)) refl → ⊥
  distinct-sites a h = false≢true
    (cong (λ p → subst Port.Address (cong site-clock p) false) h ∙ Port.port₀)

  non-set : {A : Fam G} {u : Section A} (a : Tm G A u) → isSet (Form A) → ⊥
  non-set a truncated = distinct-sites a (truncated _ _ _ _)

  -- Making source instId into a natural identity law on the entire
  -- presented space requires a new square. Its naturality along instId
  -- itself would identify the two contraction sites just distinguished.
  no-natural-source-unit : {A : Fam G} {u : Section A} (a : Tm G A u)
    (h : (z : Form A) → change ident z ≡ z) →
    ({v : Section A} (t : Tm G A v) → h (node t) ≡ edge (instId t) refl) → ⊥
  no-natural-source-unit a h agrees = distinct-sites a
    (sym (compPathr-cancel (sym p) root) ∙ cong (_∙ sym p) (sym commutes) ∙
     compPathr-cancel (sym p) nested)
    where
    p = edge (instId a) refl
    root = edge (instId (inst a ident)) refl
    nested = edge (reindexConv ident (instId a)) refl
    naturality : nested ∙ h (node a) ≡ h (node (inst a ident)) ∙ p
    naturality = Square→compPath (λ i j → h (p i) j)
    commutes : nested ∙ p ≡ root ∙ p
    commutes = cong (nested ∙_) (sym (agrees a)) ∙ naturality ∙
               cong (_∙ p) (agrees (inst a ident))
