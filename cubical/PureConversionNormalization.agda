{-# OPTIONS --cubical --safe --guardedness #-}
module PureConversionNormalization where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.GroupoidLaws using (assoc; rUnit; lUnit; symDistr)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (Unit; tt)
import DependentSyntax

open import Cubical.Data.Bool.Base using (Bool; true; false)
import PureConversionChains
import PureConversionInduction

-- Normalization and readback form a retraction. Reassociation and reversal
-- preserve the interpreted path, including its action on a dependent payload.
module Normalization {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) where
  open PureConversionChains.Normalization X F public
  open DependentSyntax.Language X F
  module I = PureConversionInduction.Fold X F
  private variable G D : Type ℓ

  -- Soundness here compares two paths, and therefore applies to observations
  -- in dependent families. In particular betaCoe's substRefl cell survives.
  step-path : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} → Signed G a b → (g : G) → meaning a g ≡ meaning b g
  step-path e = sound (quote-step e)

  run : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} → Chain G a b → (g : G) → meaning a g ≡ meaning b g
  run xs = sound (readback xs)

  append-path : {A : Fam G} {x y z : Node G A} (xs : Walk Relation x y) (ys : Walk Relation y z) (g : G) →
                run (xs ++ ys) g ≡ run xs g ∙ run ys g
  append-path nil ys g = lUnit (run ys g)
  append-path (e ▹ xs) ys g =
    cong (step-path e g ∙_) (append-path xs ys g) ∙ assoc (step-path e g) (run xs g) (run ys g)

  flip-path : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} → (e : Signed G a b) (g : G) → step-path (flip-step e) g ≡ sym (step-path e g)
  flip-path (forward e) g = refl
  flip-path (backward e) g = refl

  reverse-path : {A : Fam G} {x y z : Node G A} (xs : Walk Relation x y) (ys : Walk Relation x z) (g : G) →
                 run (rev-onto xs ys) g ≡ sym (run xs g) ∙ run ys g
  reverse-path nil ys g = lUnit (run ys g)
  reverse-path (e ▹ xs) ys g =
    reverse-path xs (flip-step e ▹ ys) g ∙
    cong (λ p → sym (run xs g) ∙ p ∙ run ys g) (flip-path e g) ∙
    assoc (sym (run xs g)) (sym (step-path e g)) (run ys g) ∙
    cong (_∙ run ys g) (sym (symDistr (step-path e g) (run xs g)))

  mapped-step-path : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} → {s : D → G} (σ : Sub D G s) (e : Signed G a b) (d : D) →
                     step-path (map-step σ e) d ≡ step-path e (s d)
  mapped-step-path σ (forward e) d = refl
  mapped-step-path σ (backward e) d = refl

  mapped-path : {A : Fam G} {x y : Node G A} {s : D → G} (σ : Sub D G s) (xs : Walk Relation x y) (d : D) →
                run (map-chain σ xs) d ≡ run xs (s d)
  mapped-path σ nil d = refl
  mapped-path σ (e ▹ xs) d = cong₂ _∙_ (mapped-step-path σ e d) (mapped-path σ xs d)

  record Normalized {G : Type ℓ} {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v}
                    (e : Conv G a b) : Type (ℓ-suc ℓ) where
    constructor result
    field
      chain : Chain G a b
      preserves : (g : G) → run chain g ≡ sound e g
      atom : (p : Atomic e) → chain ≡ single (forward (rule e p))

  -- Atomicity only classifies a derivation. It puts no truncation on the
  -- original proof, its semantic path, or the observable fiber over it.
  seen-prop : (b : Bool) → isProp (Seen b)
  seen-prop true tt tt = refl
  seen-prop false ()

  one-result : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} →
    (e : Conv G a b) → Atomic e → Normalized e
  one-result e p = result (single (forward (rule e p))) (λ g → sym (rUnit (sound e g)))
    (λ q → cong (λ a → single (forward (rule e a))) (seen-prop (Source.forward e) p q))

  normal-algebra : I.Algebra Normalized
  I.Algebra.unit-case normal-algebra a = result nil (λ _ → refl) (λ ())
  I.Algebra.inv-case normal-algebra e (result xs p q) = result (rev-onto xs nil)
    (λ g → reverse-path xs nil g ∙ sym (rUnit (sym (run xs g))) ∙ cong sym (p g)) (λ ())
  I.Algebra.seq-case normal-algebra e f (result xs p q) (result ys r t) = result (xs ++ ys)
    (λ g → append-path xs ys g ∙ cong₂ _∙_ (p g) (r g)) (λ ())
  I.Algebra.sub-case normal-algebra {s = s} σ e (result xs p q) = result (map-chain σ xs)
    (λ g → mapped-path σ xs g ∙ p (s g)) (λ a → cong (map-chain σ) (q a))
  I.Algebra.primitive-case normal-algebra = one-result

  normalize : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} → (e : Conv G a b) → Normalized e
  normalize = I.fold normal-algebra

  flatten : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} → Conv G a b → Chain G a b
  flatten e = Normalized.chain (normalize e)

  path-preservation : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} → (e : Conv G a b) (g : G) → run (flatten e) g ≡ sound e g
  path-preservation e = Normalized.preserves (normalize e)

  flatten-edge : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} → (e : Edge G a b) → flatten (quote-edge e) ≡ single (forward e)
  flatten-edge (rule e p) = Normalized.atom (normalize e) p

  flatten-step : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} → (e : Signed G a b) → flatten (quote-step e) ≡ single e
  flatten-step (forward e) = flatten-edge e
  flatten-step (backward e) = cong (λ xs → rev-onto xs nil) (flatten-edge e)

  stable : {A : Fam G} {x y : Node G A} (xs : Walk Relation x y) → flatten (readback xs) ≡ xs
  stable nil = refl
  stable (e ▹ xs) = cong₂ _++_ (flatten-step e) (stable xs)

  transport-preservation : ∀ {ℓ′} {G : Type ℓ} {A : Fam G} {u v : Section A}
    {a : Tm G A u} {b : Tm G A v} (e : Conv G a b) (g : G)
    (P : A g → Type ℓ′) (payload : P (u g)) →
    subst P (run (flatten e) g) payload ≡ subst P (sound e g) payload
  transport-preservation e g P payload = cong (λ p → subst P p payload) (path-preservation e g)
