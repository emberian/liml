{-# OPTIONS --cubical --safe --guardedness #-}
module ClockCoverRigidity where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; -_; _·_)
open import Cubical.Data.Int.Properties using (·IdL; ·IdR; ·Comm; ·Assoc; ·AnnihilR; ·lCancel;
  ·rCancel; -DistL·; -DistR·; -Involutive; -Cancel''; discreteℤ; pos·pos; injPos)
open import Cubical.Data.Nat.Base as N using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Properties using (+-suc; +-comm; snotz; injSuc)
open import Cubical.Data.Nat.Order as O using (_≤_; ≤SumLeft; ≤-k+; ≤-trans; ≤-refl; ≤-suc; zero-≤; suc-≤-suc)
open import Cubical.Relation.Nullary.Base using (yes; no)
import Cubical.Data.Empty.Base as Empty
import ClockCoverPolicy as M
import ChartProofTails as T
import ChartProofTransformer as E

-- Every noninvertible, nonconstant circle change has magnitude at
-- least two. For finite chart source its repeated application reaches
-- the proven tail from every nonzero input. This quantifies over all
-- finite source programs, including compositions with large guards.
module Expanding (m : ℕ) where
  d = pos (suc (suc m))

  private
    step : ℕ → ℕ
    step k = k + (suc m N.· suc k)

    product : (k : ℕ) → d · pos (suc k) ≡ pos (suc (step k))
    product k = sym (pos·pos (suc (suc m)) (suc k))

    advances : (k : ℕ) → suc k ≤ step k
    advances k = subst (_≤ step k) (+-comm k 1)
      (≤-k+ {k = k} (suc-≤-suc zero-≤))

    -- Move backward through the scalable tail, with an explicit finite
    -- number of iterations independent of assumed monotonicity of f.
    propagate : (P : ℕ → Type) (cut : ℕ) →
      ((k : ℕ) → P (step k) → P k) → ((k : ℕ) → cut ≤ k → P k) → (k : ℕ) → P k
    propagate P cut back tail k = walk cut k ≤SumLeft
      where
      walk : (fuel k : ℕ) → cut ≤ fuel + k → P k
      walk zero k inside = tail k inside
      walk (suc fuel) k inside = back k (walk fuel (step k)
        (≤-trans inside (subst (_≤ fuel + step k) (+-suc fuel k)
          (≤-k+ {k = fuel} (advances k)))))

    nonzero : d ≡ pos 0 → Empty.⊥
    nonzero h = snotz (injPos h)

    fixed-zero : (z : ℤ) → z ≡ d · z → z ≡ pos 0
    fixed-zero z fixed with discreteℤ z (pos 0)
    ... | yes e = e
    ... | no nz = Empty.rec (snotz (injSuc (injPos
        (·rCancel z d (pos 1) (sym fixed ∙ sym (·IdL z)) nz))))

  module Editor (f : E.Program) (law : M.Bill (E.eval f) d) where
    private
      B = T.bound f

      at-next : (k : ℕ) → E.table f (step k) ≡ d · E.table f k
      at-next k = sym (cong (E.eval f) (product k)) ∙ law (pos (suc k))

      tail-slope : (b : T.Bound (E.table f)) →
        Σ[ c ∈ ℤ ] ((k : ℕ) → T.cut b ≤ k → E.table f k ≡ c · pos (suc k))
      tail-slope (T.eventual cut (T.slope c) agrees) = c , agrees
      tail-slope (T.eventual cut (T.constant z) agrees) = pos 0 , λ k inside → agrees k inside ∙ fixed-zero z fixed
        where
        fixed : z ≡ d · z
        fixed = sym (agrees (step cut) (≤-trans (≤-suc ≤-refl) (advances cut)))
          ∙ at-next cut ∙ cong (d ·_) (agrees cut ≤-refl)

    coefficient : ℤ
    coefficient = fst (tail-slope B)

    private
      c = coefficient

      back : (k : ℕ) → E.table f (step k) ≡ c · pos (suc (step k)) →
        E.table f k ≡ c · pos (suc k)
      back k next = ·lCancel d (E.table f k) (c · pos (suc k))
        (sym (at-next k) ∙ next ∙ cong (c ·_) (sym (product k))
          ∙ ·Assoc c d (pos (suc k)) ∙ cong (_· pos (suc k)) (·Comm c d) ∙ sym (·Assoc d c (pos (suc k))))
        nonzero

      positive = propagate (λ k → E.table f k ≡ c · pos (suc k)) (T.cut B) back (snd (tail-slope B))

    linear : (n : ℤ) → E.eval f n ≡ coefficient · n
    linear (pos zero) = -Cancel'' (E.eval f (pos 0)) (E.odd f (pos 0)) ∙ sym (·AnnihilR c)
    linear (pos (suc k)) = positive k
    linear (negsuc k) = E.odd f (pos (suc k)) ∙ cong -_ (positive k) ∙ -DistR· c (pos (suc k))

    universal : M.All (E.eval f)
    universal = subst M.All (sym (funExt linear)) (M.scalar coefficient)

  -- The signed negative covering imposes precisely the same obligation.
  positive-bill : (f : E.Program) → M.Bill (E.eval f) (- d) → M.Bill (E.eval f) d
  positive-bill f h n = sym (-Involutive (E.eval f (d · n)))
    ∙ cong -_ (sym (E.odd f (d · n)) ∙ cong (E.eval f) (-DistL· d n) ∙ h n ∙ sym (-DistL· d (E.eval f n)))
    ∙ -Involutive (d · E.eval f n)
