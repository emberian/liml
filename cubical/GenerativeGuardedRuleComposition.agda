{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGuardedRuleComposition where

open import Cubical.Foundations.Prelude
import GenerativeGuardedFamily as Source
import GenerativeGuardedFamilyMeaning as Meaning
import GenerativeGuardedFamilyIndices as Indices
import GenerativeGuardedFamilyRules as Rules
import GenerativeGuardedRuleRelabel as Relabel

-- Fill the fourth edge of a square of rules. The rule's input and
-- output predicates can both change along either dimension.
private
  back : ∀ {ℓ} (T : I → I → Type ℓ) (l : (j : I) → T j i0) (r : (j : I) → T j i1) →
    PathP (T i1) (l i1) (r i1) → PathP (T i0) (l i0) (r i0)
  back T l r edge i = comp (λ j → T (~ j) i)
    (λ j → λ { (i = i0) → l (~ j) ; (i = i1) → r (~ j) }) (edge i)

module Action {ℓ κ ι} (sig : Source.Signature) {P : Type ℓ} {Q : Type κ} {R : Type ι}
    (f : P → Q) (g : Q → R) (h : P → R) (point : (p : P) → g (f p) ≡ h p) where
  module F = Source.Language sig
  module V = Indices.In sig
  module D = Rules.Proofs sig P
  module E = Rules.Proofs sig R
  module First = Relabel.Relabel sig f
  module Second = Relabel.Relabel sig g
  module Direct = Relabel.Relabel sig h
  module A = F.Action f g h point

  private
    -- There are two successive endpoint casts at rewrite after two
    -- relabelings. Their middle edge has one specialization still left
    -- to commute. Compute the two squares by induction on the family.
    mid : ∀ {Ω Ξ} (σ : V.Sub Ω Ξ) (a : F.Family P Ω) →
      F.map-family g (V.instantiate σ (F.map-family f a)) ≡ V.instantiate σ (F.map-family h a)
    mid σ F.one = refl
    mid σ (F.same x y) = refl
    mid σ (F.both a b) i = F.both (mid σ a i) (mid σ b i)
    mid σ (F.ask m p a) i = F.ask m (point p i) (mid (V.lift-sub σ) a i)
    mid σ (F.each m p a) i = F.each m (point p i) (mid (V.lift-sub σ) a i)

    first-square : ∀ {Ω Ξ} (σ : V.Sub Ω Ξ) (a : F.Family P Ω) →
      Square (A.family (V.instantiate σ a)) (mid σ a)
        (cong (F.map-family g) (First.specialize σ a)) (Direct.specialize σ a)
    first-square σ F.one _ _ = F.one
    first-square σ (F.same x y) _ _ = F.same (V.apply σ x) (V.apply σ y)
    first-square σ (F.both a b) j i = F.both (first-square σ a j i) (first-square σ b j i)
    first-square σ (F.ask m p a) j i = F.ask m (point p i) (first-square (V.lift-sub σ) a j i)
    first-square σ (F.each m p a) j i = F.each m (point p i) (first-square (V.lift-sub σ) a j i)

    second-square : ∀ {Ω Ξ} (σ : V.Sub Ω Ξ) (a : F.Family P Ω) →
      Square (mid σ a) (cong (V.instantiate σ) (A.family a))
        (Second.specialize σ (F.map-family f a)) refl
    second-square σ F.one _ _ = F.one
    second-square σ (F.same x y) _ _ = F.same (V.apply σ x) (V.apply σ y)
    second-square σ (F.both a b) j i = F.both (second-square σ a j i) (second-square σ b j i)
    second-square σ (F.ask m p a) j i = F.ask m (point p i) (second-square (V.lift-sub σ) a j i)
    second-square σ (F.each m p a) j i = F.each m (point p i) (second-square (V.lift-sub σ) a j i)

  compose : ∀ {Ω B C} (d : D.Rule {Ω} B C) →
    PathP (λ i → E.Rule (A.family B i) (A.family C i))
      (Second.map-rule (First.map-rule d)) (Direct.map-rule d)
  compose D.identity i = E.identity
  compose (D.then-r d e) i = E.then-r (compose d i) (compose e i)
  compose (D.pair-r d e) i = E.pair-r (compose d i) (compose e i)
  compose D.left i = E.left
  compose D.right i = E.right
  compose (D.reflexive x) i = E.reflexive x
  compose (D.rewrite-r a x y) = back
    (λ j i → E.Rule (F.both (F.same x y) (first-square (V.single x) a j i))
                     (first-square (V.single y) a j i))
    (λ j → Second.map-rule (First.rewrite-path a x y j)) (λ j → Direct.rewrite-path a x y j)
    (back (λ j i → E.Rule (F.both (F.same x y) (second-square (V.single x) a j i))
                          (second-square (V.single y) a j i))
      (λ j → Second.rewrite-path (F.map-family f a) x y j) (λ _ → E.rewrite-r (F.map-family h a) x y)
      (λ i → E.rewrite-r (A.family a i) x y))
  compose (D.offer-r d) i = E.offer-r (compose d i)
  compose (D.handle-r d) i = E.handle-r (compose d i)
  compose D.respond i = E.respond

  module Installed (K : Type ι) {left right : Meaning.Over.Registry sig K R} (providers : left ≡ right) where
    private module VM = Meaning.Over.At sig K R

    execute : ∀ {Ω B C} (d : D.Rule {Ω} B C) {c c′ : K} (cut : c ≡ c′)
      {ξ : VM.Values left Ω} {ζ : VM.Values right Ω} (values : PathP (λ i → VM.Values (providers i) Ω) ξ ζ)
      {x : VM.Holds left (F.map-family g (F.map-family f B)) c ξ} {y : VM.Holds right (F.map-family h B) c′ ζ} →
      PathP (λ i → VM.Holds (providers i) (A.family B i) (cut i) (values i)) x y →
      PathP (λ i → VM.Holds (providers i) (A.family C i) (cut i) (values i))
        (E.Installed.execute K left (Second.map-rule (First.map-rule d)) c ξ x)
        (E.Installed.execute K right (Direct.map-rule d) c′ ζ y)
    execute d cut values old i = E.Installed.execute K (providers i) (compose d i) (cut i) (values i) (old i)

module Identity {ℓ} (sig : Source.Signature) (P : Type ℓ) where
  module F = Source.Language sig
  module V = Indices.In sig
  module R = Rules.Proofs sig P
  module Id = Relabel.Relabel sig (λ (p : P) → p)

  family : ∀ {Ω} (A : F.Family P Ω) → F.map-family (λ p → p) A ≡ A
  family F.one = refl
  family (F.same x y) = refl
  family (F.both a b) i = F.both (family a i) (family b i)
  family (F.ask m p a) i = F.ask m p (family a i)
  family (F.each m p a) i = F.each m p (family a i)

  private
    unit-square : ∀ {Ω Ξ} (σ : V.Sub Ω Ξ) (a : F.Family P Ω) →
      Square (family (V.instantiate σ a)) (cong (V.instantiate σ) (family a)) (Id.specialize σ a) refl
    unit-square σ F.one _ _ = F.one
    unit-square σ (F.same x y) _ _ = F.same (V.apply σ x) (V.apply σ y)
    unit-square σ (F.both a b) j i = F.both (unit-square σ a j i) (unit-square σ b j i)
    unit-square σ (F.ask m p a) j i = F.ask m p (unit-square (V.lift-sub σ) a j i)
    unit-square σ (F.each m p a) j i = F.each m p (unit-square (V.lift-sub σ) a j i)

  identity : ∀ {Ω A B} (r : R.Rule {Ω} A B) →
    PathP (λ i → R.Rule (family A i) (family B i)) (Id.map-rule r) r
  identity R.identity i = R.identity
  identity (R.then-r d e) i = R.then-r (identity d i) (identity e i)
  identity (R.pair-r d e) i = R.pair-r (identity d i) (identity e i)
  identity R.left i = R.left
  identity R.right i = R.right
  identity (R.reflexive x) i = R.reflexive x
  identity (R.rewrite-r A x y) = back
    (λ j i → R.Rule (F.both (F.same x y) (unit-square (V.single x) A j i))
                    (unit-square (V.single y) A j i))
    (λ j → Id.rewrite-path A x y j) (λ _ → R.rewrite-r A x y) (λ i → R.rewrite-r (family A i) x y)
  identity (R.offer-r d) i = R.offer-r (identity d i)
  identity (R.handle-r d) i = R.handle-r (identity d i)
  identity R.respond i = R.respond
