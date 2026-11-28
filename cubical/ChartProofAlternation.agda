{-# OPTIONS --cubical --safe --guardedness #-}
module ChartProofAlternation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_; zero-≤; suc-≤-suc; ≤-suc)
open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Data.Int.Base using (ℤ; pos; abs; _·_)
open import Cubical.Data.Int.Properties using (·Comm; isIntegralℤ)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.List.Base using (List)
import ChartProofTransformer as P
import ChartProofTails as T
import CircleChartPolicy as C

-- Alternate stay and one forward turn on consecutive positive
-- magnitudes. The chart semantics supplies the corresponding reverse
-- operation and its covariance under every pointed reinstallation.
alternating : ℕ → ℤ
alternating zero = pos 0
alternating (suc zero) = pos 1
alternating (suc (suc k)) = alternating k

chart : C.Policies
chart = invEq C.tables alternating

private
  twice : ℕ → ℕ
  twice zero = zero
  twice (suc n) = suc (suc (twice n))

  beyond : (n : ℕ) → n ≤ twice n
  beyond zero = zero-≤
  beyond (suc n) = ≤-suc (suc-≤-suc (beyond n))

  even : (n : ℕ) → alternating (twice n) ≡ pos 0
  even zero = refl
  even (suc n) = even n

  odd : (n : ℕ) → alternating (suc (twice n)) ≡ pos 1
  odd zero = refl
  odd (suc n) = odd n

  apart : pos 1 ≡ pos 0 → ⊥
  apart e = snotz (cong abs e)

-- Beyond every proposed cutoff there are adjacent zero and one
-- entries. The zero kills a linear slope, hence the next one excludes
-- that slope. It likewise excludes the preceding constant value.
no-bound : T.Bound alternating → ⊥
no-bound (T.eventual n (T.constant c) agreement) = apart
  (sym (odd n) ∙ agreement (suc (twice n)) (≤-suc (beyond n))
   ∙ sym (agreement (twice n) (beyond n)) ∙ even n)
no-bound (T.eventual n (T.slope c) agreement) = apart
  (sym (odd n) ∙ agreement (suc (twice n)) (≤-suc (beyond n))
   ∙ cong (_· pos (suc (suc (twice n)))) killed)
  where
  magnitude = pos (suc (twice n))
  killed : c ≡ pos 0
  killed = isIntegralℤ magnitude c (·Comm magnitude c ∙ sym (agreement (twice n) (beyond n)) ∙ even n)
    (λ z → snotz (cong abs z))

no-source : (p : P.Program) → P.table p ≡ alternating → ⊥
no-source p eq = no-bound (subst T.Bound eq (T.bound p))

no-installation : (p : P.Program) → P.policy p ≡ chart → ⊥
no-installation p eq = no-source p (cong (fst C.tables) eq ∙ secEq C.tables alternating)

-- Each finite observation still has an executable witness, even when
-- the same winding occurs more than once in the observed selection.
on-selection : (ks : List ℕ) → Σ[ p ∈ P.Program ] ((k : ℕ) → P.member k ks → P.table p k ≡ alternating k)
on-selection ks = P.near alternating ks (P.set (pos 0)) , P.interpolate alternating ks (P.set (pos 0))
