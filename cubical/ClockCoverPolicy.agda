{-# OPTIONS --cubical --safe --guardedness #-}
module ClockCoverPolicy where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Sigma.Properties using (Σ≡Prop)
open import Cubical.Data.Int.Base using (ℤ; pos; _·_)
open import Cubical.Data.Int.Properties using (·IdR; ·Comm; ·Assoc; isSetℤ; injPos)
open import Cubical.Data.Nat.Properties using (injSuc; znots)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.HITs.S1.Base as C using (S¹; base; loop)
import ClockProofTransformer as U
import CircleChartPolicy as Chart
import ChartProofTransformer as E

-- A clock change now need only be a pointed map. A covering may
-- multiply the incoming winding; a change of chart is invertible.
Map = Σ[ f ∈ (S¹ → S¹) ] f base ≡ base

carry : Map → base ≡ base → base ≡ base
carry (f , e) h = subst (λ z → z ≡ z) e (cong f h)

acts : Map → ℤ → ℤ
acts m n = C.winding (carry m (C.intLoop n))

degree : Map → ℤ
degree m = C.winding (carry m loop)

commute : (m : Map) (f : U.Program) (h : base ≡ base) →
  carry m (U.run f h) ≡ U.run f (carry m h)
commute (g , e) f h = cong (subst (λ z → z ≡ z) e) (U.natural g f h) ∙ U.rebase e f (cong g h)

action : (m : Map) (n : ℤ) → acts m n ≡ degree m · n
action m n = cong (λ h → C.winding (carry m h)) (sym (U.turns n))
  ∙ cong C.winding (commute m (U.power n) loop) ∙ U.power-count n (carry m loop) ∙ ·Comm n (degree m)

wind : ℤ → Map
wind k = U.wrap (C.intLoop k) , refl

count : (k : ℤ) → degree (wind k) ≡ k
count k = cong C.winding (substRefl {B = λ z → z ≡ z} (C.intLoop k)) ∙ C.windingℤLoop k

Agrees : (ℤ → ℤ) → Map → Type
Agrees f m = (n : ℤ) → f (acts m n) ≡ acts m (f n)

Bill : (ℤ → ℤ) → ℤ → Type
Bill f k = (n : ℤ) → f (k · n) ≡ k · f n

pay : ∀ f m → Bill f (degree m) → Agrees f m
pay f m h n = cong f (action m n) ∙ h n ∙ sym (action m (f n))

require : ∀ f m → Agrees f m → Bill f (degree m)
require f m h n = sym (cong f (action m n)) ∙ h n ∙ action m (f n)

-- Two orders of actual program execution implement the two sides of
-- the coverage obligation. This statement is about every future input.
probe : ℤ → E.Program
probe k = E.linear (U.power k)

probe-correct : (k n : ℤ) → E.eval (probe k) n ≡ k · n
probe-correct k n = cong (_· n)
  (sym (U.computes (U.power k)) ∙ cong C.winding (U.turns k) ∙ C.windingℤLoop k)

Swap : E.Program → ℤ → Type
Swap f k = (n : ℤ) → E.eval (E.compose (probe k) f) n ≡ E.eval (E.compose f (probe k)) n

install : (f : E.Program) (m : Map) → Swap f (degree m) → Agrees (E.eval f) m
install f m h = pay (E.eval f) m λ n → sym (cong (E.eval f) (probe-correct (degree m) n))
  ∙ h n ∙ probe-correct (degree m) (E.eval f n)

inspect : (f : E.Program) (m : Map) → Agrees (E.eval f) m → Swap f (degree m)
inspect f m h n = cong (E.eval f) (probe-correct (degree m) n) ∙ require (E.eval f) m h n
  ∙ sym (probe-correct (degree m) (E.eval f n))

All : (ℤ → ℤ) → Type
All f = (m : Map) → Agrees f m

-- Requiring every circle-to-circle clock change already recovers the
-- integer degree classification. No mapping to other spaces is needed.
determined : (f : ℤ → ℤ) → All f → (n : ℤ) → f n ≡ f (pos 1) · n
determined f h n = sym (cong f (·IdR n)) ∙ bill (pos 1) ∙ ·Comm n (f (pos 1))
  where
  bill = subst (Bill f) (count n) (require f (wind n) (h (wind n)))

scalar : (d : ℤ) → All (d ·_)
scalar d m = pay (d ·_) m λ n → ·Assoc d (degree m) n ∙ cong (_· n) (·Comm d (degree m))
  ∙ sym (·Assoc (degree m) d n)

policies : Σ (ℤ → ℤ) All ≃ ℤ
policies = isoToEquiv (iso (λ p → fst p (pos 1)) (λ d → (d ·_) , scalar d) ·IdR
  (λ p → Σ≡Prop (λ f → isPropΠ λ _ → isPropΠ λ _ → isSetℤ _ _) (funExt λ n → sym (determined (fst p) (snd p) n))))

-- Saturation passed every equivalence of the pointed circle. A single
-- double covering already refuses its installation on arbitrary inputs.
saturation = E.set (pos 1)

charts-admit : Chart.Covariant (E.eval saturation)
charts-admit = snd (E.policy saturation)

double-denies : Agrees (E.eval saturation) (wind (pos 2)) → ⊥
double-denies h = znots (injSuc (injPos (bill (pos 1))))
  where
  bill = subst (Bill (E.eval saturation)) (count (pos 2)) (require (E.eval saturation) (wind (pos 2)) h)
