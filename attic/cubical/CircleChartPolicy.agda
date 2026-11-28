{-# OPTIONS --cubical --safe --guardedness #-}
module CircleChartPolicy where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEq; secEq)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Sigma.Properties using (Σ≡Prop)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Nat.Base as Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Properties using (snotz; znots; injSuc)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; -_; _·_; abs)
open import Cubical.Data.Int.Properties using (·IdR; ·Comm; -Involutive; isSetℤ; -Cancel''; abs·; abs→⊎)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.HITs.S1.Base as C using (S¹; base; loop)
import ClockProofTransformer as P

-- A local circle chart may change its origin by a specified path.
-- The maps here range over ALL pointed self-equivalences of the circle.
Chart = Σ[ e ∈ (S¹ ≃ S¹) ] (fst e base ≡ base)

turn : Chart → (base ≡ base) ≃ (base ≡ base)
turn (e , p) = congEquiv {x = base} {y = base} e ∙ₑ pathToEquiv (λ i → p i ≡ p i)

induced : Chart → ℤ → ℤ
induced e n = C.winding (fst (turn e) (C.intLoop n))

orientation : Chart → ℤ
orientation e = C.winding (fst (turn e) loop)

private
  commute : (e : Chart) (f : P.Program) (h : base ≡ base) →
    fst (turn e) (P.run f h) ≡ P.run f (fst (turn e) h)
  commute (e , p) f h = cong (subst (λ z → z ≡ z) p) (P.natural (fst e) f h)
    ∙ P.rebase p f (cong (fst e) h)

action : (e : Chart) (n : ℤ) → induced e n ≡ n · orientation e
action e n = cong (λ q → C.winding (fst (turn e) q)) (sym (P.turns n))
  ∙ cong C.winding (commute e (P.power n) loop) ∙ P.power-count n (fst (turn e) loop)

private
  zero-product : (n : ℕ) → n Nat.· 0 ≡ 0
  zero-product zero = refl
  zero-product (suc n) = zero-product n

  unit : (a b : ℕ) → a Nat.· b ≡ 1 → b ≡ 1
  unit a zero e = Empty.rec (znots (sym (zero-product a) ∙ e))
  unit a (suc zero) _ = refl
  unit zero (suc (suc b)) e = Empty.rec (znots e)
  unit (suc a) (suc (suc b)) e = Empty.rec (snotz (injSuc e))

abstract
  direction : (e : Chart) → (orientation e ≡ pos 1) ⊎ (orientation e ≡ negsuc 0)
  direction e = abs→⊎ (orientation e) 1 (unit (abs z) (abs (orientation e))
    (sym (abs· z (orientation e)) ∙ cong abs (sym (action e z) ∙ onto)))
    where
    old : base ≡ base
    old = invEq (turn e) (C.intLoop (pos 1))
    z : ℤ
    z = C.winding old
    onto : induced e z ≡ pos 1
    onto = cong (λ h → C.winding (fst (turn e) h)) (C.decodeEncode base old)
      ∙ cong C.winding (secEq (turn e) (C.intLoop (pos 1))) ∙ C.windingℤLoop (pos 1)

Odd : (ℤ → ℤ) → Type
Odd f = (n : ℤ) → f (- n) ≡ - f n

Covariant : (ℤ → ℤ) → Type
Covariant f = (e : Chart) (n : ℤ) → f (induced e n) ≡ induced e (f n)

private
  forward : (e : Chart) → orientation e ≡ pos 1 → (n : ℤ) → induced e n ≡ n
  forward e h n = action e n ∙ cong (n ·_) h ∙ ·IdR n

  backward : (e : Chart) → orientation e ≡ negsuc 0 → (n : ℤ) → induced e n ≡ - n
  backward e h n = action e n ∙ cong (n ·_) h ∙ ·Comm n (negsuc 0)

covariant : (f : ℤ → ℤ) → Odd f → Covariant f
covariant f flip-law e n = pick (direction e)
  where
  pick : ((orientation e ≡ pos 1) ⊎ (orientation e ≡ negsuc 0)) →
    f (induced e n) ≡ induced e (f n)
  pick (inl d) = cong f (forward e d n) ∙ sym (forward e d (f n))
  pick (inr d) = cong f (backward e d n) ∙ flip-law n ∙ sym (backward e d (f n))

mirror : S¹ → S¹
mirror base = base
mirror (loop i) = loop (~ i)

twice : (x : S¹) → mirror (mirror x) ≡ x
twice base = refl
twice (loop i) = refl

reflection : Chart
reflection = isoToEquiv (iso mirror mirror twice twice) , refl

minus-one : orientation reflection ≡ negsuc 0
minus-one = cong C.winding (substRefl {B = λ z → z ≡ z} (sym loop)) ∙ C.windingℤLoop (negsuc 0)

odd : (f : ℤ → ℤ) → Covariant f → Odd f
odd f natural n = sym (cong f (backward reflection minus-one n))
  ∙ natural reflection n ∙ backward reflection minus-one (f n)

-- All magnitudes may be programmed independently. Every such choice
-- commutes with every pointed circle equivalence. The coherence is
-- proof-irrelevant here because the observed output coordinates are integers.
Policies = Σ (ℤ → ℤ) Covariant

install : (ℕ → ℤ) → ℤ → ℤ
install table (pos zero) = pos zero
install table (pos (suc n)) = table n
install table (negsuc n) = - table n

symmetry : (table : ℕ → ℤ) → Odd (install table)
symmetry table (pos zero) = refl
symmetry table (pos (suc n)) = refl
symmetry table (negsuc n) = sym (-Involutive (table n))

tables : Policies ≃ (ℕ → ℤ)
tables = isoToEquiv (iso (λ p n → fst p (pos (suc n)))
  (λ table → install table , covariant (install table) (symmetry table)) (λ _ → refl)
  (λ p → Σ≡Prop (λ f → isPropΠ λ _ → isPropΠ λ _ → isSetℤ _ _) (funExt (restore p))))
  where
  restore : (p : Policies) (n : ℤ) → install (λ k → fst p (pos (suc k))) n ≡ fst p n
  restore (f , h) (pos zero) = sym (-Cancel'' (f (pos zero)) (odd f h (pos zero)))
  restore _ (pos (suc n)) = refl
  restore (f , h) (negsuc n) = sym (odd f h (pos (suc n)))
