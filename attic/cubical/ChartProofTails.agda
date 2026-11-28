{-# OPTIONS --cubical --safe --guardedness #-}
module ChartProofTails where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base as N using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Properties using (discreteℕ)
open import Cubical.Data.Nat.Order using (_≤_; ≤SumLeft; ≤SumRight; ≤-trans; ¬m<m)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; _·_; -_)
open import Cubical.Data.Int.Properties using (negsuc·pos)
open import Cubical.Relation.Nullary.Base using (yes; no)
import Cubical.Data.Empty as Empty
import ClockProofTransformer as U
import ChartProofTransformer as P
open import ChartProofTailData public
open import ChartProofTailAction

private
  positive : ∀ g (B : Bound (P.table g)) m k → cut B ≤ k →
    P.eval g (pos (suc m) · pos (suc k)) ≡ apply (stretch m (tail B)) k
  positive g B m k large = cong (P.eval g) (product m k)
    ∙ agrees B (index m k) (≤-trans large ≤SumLeft)
    ∙ scaled m k (tail B)

  negative : ∀ g (B : Bound (P.table g)) m k → cut B ≤ k →
    P.eval g (negsuc m · pos (suc k)) ≡ apply (neg (stretch m (tail B))) k
  negative g B m k large = cong (P.eval g) (negsuc·pos m (suc k))
    ∙ P.odd g (pos (suc m) · pos (suc k))
    ∙ cong -_ (positive g B m k large)
    ∙ negate (stretch m (tail B)) k

  skip : ∀ m f g k → m ≤ k → P.table (P.at m f g) k ≡ P.table g k
  skip m f g k beyond with discreteℕ m (suc k)
  ... | yes e = Empty.rec (¬m<m {m = k} (subst (_≤ k) e beyond))
  ... | no _ = refl

  after : ∀ f g → Bound (P.table f) → Bound (P.table g) → Bound (P.table (P.compose f g))
  after f g (eventual n (constant c) ok) B =
    eventual n (constant (P.eval g c)) (λ k large → cong (P.eval g) (ok k large))
  after f g (eventual n (slope (pos zero)) ok) B =
    eventual n (constant (P.eval g (pos zero))) (λ k large → cong (P.eval g) (ok k large))
  after f g (eventual n (slope (pos (suc m))) ok) B =
    eventual (n + cut B) (stretch m (tail B)) (λ k large →
      cong (P.eval g) (ok k (≤-trans ≤SumLeft large))
      ∙ positive g B m k (≤-trans ≤SumRight large))
  after f g (eventual n (slope (negsuc m)) ok) B =
    eventual (n + cut B) (neg (stretch m (tail B))) (λ k large →
      cong (P.eval g) (ok k (≤-trans ≤SumLeft large))
      ∙ negative g B m k (≤-trans ≤SumRight large))

bound : (p : P.Program) → Bound (P.table p)
bound (P.linear f) = eventual 0 (slope (U.score f)) (λ _ _ → refl)
bound (P.set c) = eventual 0 (constant c) (λ _ _ → refl)
bound (P.at m f g) = eventual (m + cut B) (tail B) λ k large →
  skip m f g k (≤-trans ≤SumLeft large) ∙ agrees B k (≤-trans ≤SumRight large)
  where B = bound g
bound (P.compose f g) = after f g (bound f) (bound g)
