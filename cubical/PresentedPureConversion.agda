{-# OPTIONS --cubical --safe --guardedness #-}
module PresentedPureConversion where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Bool.Properties using (isSetBool; false≢true)
open import Cubical.Data.Empty.Base using (⊥; rec)
import DependentSyntax
import PureForwardSteps
import NamedPureRoutes
import PureConversionForms
import PureConversionInduction
import PureConversionChains

module Present {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) where
  open DependentSyntax.Language X F
  open PureForwardSteps.Forward X F using (forward)
  open PureConversionForms.Present X F public
  module I = PureConversionInduction.Fold X F
  open PureConversionChains.Normalization X F using (Seen)
  private variable
    D G : Type ℓ

  -- Accumulate the path and its interpretation in the same recursion, so
  -- every intermediate vertex is shared by the construction and its proof.
  record Realizes {G : Type ℓ} {A : Fam G} {u v : Section A}
    {a : Tm G A u} {b : Tm G A v} (e : Conv G a b) : Type (ℓ-suc ℓ) where
    constructor realizes
    field
      route : node a ≡ node b
      computation : (g : G) → cong (observe g) route ≡ sound e g
      on-generator : (h : forward e ≡ true) → route ≡ edge e h
  open Realizes

  private
    yes : (b : Bool) → Seen b → b ≡ true
    yes true _ = refl
    yes false ()

  algebra : I.Algebra Realizes
  I.Algebra.unit-case algebra a = realizes refl (λ _ → refl) (λ p → rec (false≢true p))
  I.Algebra.inv-case algebra e (realizes p q _) =
    realizes (sym p) (λ g → cong sym (q g)) (λ h → rec (false≢true h))
  I.Algebra.seq-case algebra e f (realizes p c _) (realizes q d _) =
    realizes (p ∙ q) (λ g → cong-∙ (observe g) p q ∙ cong₂ _∙_ (c g) (d g))
      (λ h → rec (false≢true h))
  I.Algebra.sub-case algebra {s = s} σ e (realizes p q elementary) =
    realizes (cong (change σ) p) (λ d → observe-change-path σ d p ∙ q (s d))
      (λ h → cong (cong (change σ)) (elementary h))
  I.Algebra.primitive-case algebra e h = realizes (edge e (yes (forward e) h)) (λ _ → refl)
    (λ p → cong (edge e) (isSetBool _ _ _ p))

  present : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} →
    Conv G a b → node a ≡ node b
  present e = route (I.fold algebra e)

  recover : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v}
    (e : Conv G a b) (g : G) → cong (observe g) (present e) ≡ sound e g
  recover e = computation (I.fold algebra e)

  recover-transport : ∀ {j} {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v}
    (e : Conv G a b) (g : G) (W : A g → Type j) (w : W (u g)) →
    subst W (cong (observe g) (present e)) w ≡ subst W (sound e g) w
  recover-transport e g W w = cong (λ p → subst W p w) (recover e g)

  generator-β : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v}
    (e : Conv G a b) (h : forward e ≡ true) → present e ≡ edge e h
  generator-β e = on-generator (I.fold algebra e)

  module Named = NamedPureRoutes.Present X F

  private
    map-unit : {s : D → G} {A : Fam G} {u : Section A}
      (k : Named.Stack D G s) (a : Tm G A u) → present (Named.lift-rule k (same a)) ≡ refl
    map-unit Named.here a = refl
    map-unit (Named.push k σ) a = cong (cong (change σ)) (map-unit k a)

    map-inverse : {s : D → G} {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v}
      (k : Named.Stack D G s) (e : Conv G a b) →
      present (Named.lift-rule k (inverse e)) ≡ sym (present (Named.lift-rule k e))
    map-inverse Named.here e = refl
    map-inverse (Named.push k σ) e = cong (cong (change σ)) (map-inverse k e)

    map-composition : {s : D → G} {A : Fam G} {u v w : Section A}
      {a : Tm G A u} {b : Tm G A v} {c : Tm G A w}
      (k : Named.Stack D G s) (e : Conv G a b) (f : Conv G b c) →
      Square (present (Named.lift-rule k e)) (present (Named.lift-rule k (through e f)))
             refl (present (Named.lift-rule k f))
    map-composition Named.here e f = compPath-filler (present e) (present f)
    map-composition (Named.push k σ) e f i j = change σ (map-composition k e f i j)

  -- Interpret names by composites of generating edges. The three clauses
  -- for cells show that all their reindexed boundaries hold in the free
  -- presentation, without identifying contractions at different sites.
  forget-names : {A : Fam G} → Named.Routes A → Form A
  forget-names (Named.term a) = node a
  forget-names (Named.arc e i) = present e i
  forget-names (Named.unit-cell k a i j) = map-unit k a i j
  forget-names (Named.inv-cell k e i j) = map-inverse k e i j
  forget-names (Named.seq-cell k e f i j) = map-composition k e f i j

  retract : {A : Fam G} (z : Form A) → forget-names (Named.include-generators z) ≡ z
  retract (node a) = refl
  retract (edge e h i) j = generator-β e h j i

  -- The same two-port clock now descends through every named 2-cell.
  -- These two parallel derivations can still be read apart.
  named-sites-apart : {A : Fam G} {u : Section A} (a : Tm G A u) →
    Named.arc (instId (inst a ident)) ≡ Named.arc (reindexConv ident (instId a)) → ⊥
  named-sites-apart a p = distinct-sites a
    (sym (generator-β _ refl) ∙ cong (cong forget-names) p ∙ generator-β _ refl)

  -- The converse comparison on named paths uses the structural 2-cells.
  -- Mapping the expansion of any conversion back into Routes recovers its
  -- name, including when a substitution encloses a composite derivation.
  private
    NameAgrees : I.Motive
    NameAgrees e = cong Named.include-generators (present e) ≡ Named.arc e

    agreement : I.Algebra NameAgrees
    I.Algebra.unit-case agreement a = sym (Named.unit-cell Named.here a)
    I.Algebra.inv-case agreement e h = cong sym h ∙ sym (Named.inv-cell Named.here e)
    I.Algebra.seq-case agreement e f h k =
      cong-∙ Named.include-generators (present e) (present f) ∙ cong₂ _∙_ h k ∙
      sym (Named.compose-arc Named.here e f)
    I.Algebra.sub-case agreement σ e h =
      (λ j i → Named.include-reindex σ (present e i) (~ j)) ∙ cong (cong (Named.reindex σ)) h
    I.Algebra.primitive-case agreement e h =
      cong (cong Named.include-generators) (generator-β e (yes (forward e) h))

  recover-name : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v}
    (e : Conv G a b) → cong Named.include-generators (present e) ≡ Named.arc e
  recover-name = I.fold agreement
