{-# OPTIONS --cubical --safe --guardedness #-}
module ClockCoverSpectrum where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; -_; _·_)
open import Cubical.Data.Int.Properties using (·IdL; -Cancel'')
open import Cubical.Data.Nat.Base using (zero; suc)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Empty as Empty using (⊥)
import ClockCoverPolicy as M
import ClockCoverRigidity as Rigidity
import ChartProofComparison as Solver
import ChartTableComparison as Check
import ChartProofTransformer as E

Small : ℤ → Type
Small k = (k ≡ pos 0) ⊎ ((k ≡ pos 1) ⊎ (k ≡ negsuc 0))

small-bill : (f : E.Program) (d : ℤ) → Small d → M.Bill (E.eval f) d
small-bill f d (inl z) = subst (M.Bill (E.eval f)) (sym z)
  (λ _ → -Cancel'' (E.eval f (pos 0)) (E.odd f (pos 0)))
small-bill f d (inr (inl p)) = subst (M.Bill (E.eval f)) (sym p)
  (λ n → cong (E.eval f) (·IdL n) ∙ sym (·IdL (E.eval f n)))
small-bill f d (inr (inr n)) = subst (M.Bill (E.eval f)) (sym n) (E.odd f)

private
  only-small : (f : E.Program) → (M.All (E.eval f) → ⊥) → (d : ℤ) → M.Bill (E.eval f) d → Small d
  only-small f no-law (pos zero) _ = inl refl
  only-small f no-law (pos (suc zero)) _ = inr (inl refl)
  only-small f no-law (negsuc zero) _ = inr (inr refl)
  only-small f no-law (pos (suc (suc m))) h = Empty.rec (no-law (Rigidity.Expanding.Editor.universal m f h))
  only-small f no-law (negsuc (suc m)) h = Empty.rec
    (no-law (Rigidity.Expanding.Editor.universal m f (Rigidity.Expanding.positive-bill m f h)))

-- Classification of the entire set of admissible endomorphisms for one
-- finite resident, decided by a single all-input comparison. A nonlinear
-- finite program admits exactly degrees zero, one and minus one.
data Spectrum (f : E.Program) : Type where
  all : M.All (E.eval f) → Spectrum f
  restricted : ((d : ℤ) → M.Bill (E.eval f) d → Small d) →
    ((d : ℤ) → Small d → M.Bill (E.eval f) d) → Spectrum f

spectrum : (f : E.Program) → Spectrum f
spectrum f with Solver.compare (E.compose (M.probe (pos 2)) f) (E.compose f (M.probe (pos 2)))
... | Check.agree same = all (Rigidity.Expanding.Editor.universal 0 f
  (subst (M.Bill (E.eval f)) (M.count (pos 2)) (M.require (E.eval f) (M.wind (pos 2))
    (M.install f (M.wind (pos 2)) (subst (M.Swap f) (sym (M.count (pos 2))) (λ n → cong (λ u → fst u n) same))))))
... | Check.differ k _ neq _ = restricted (only-small f denies) (small-bill f)
  where
  denies : M.All (E.eval f) → ⊥
  denies h = neq (subst (M.Swap f) (M.count (pos 2)) (M.inspect f (M.wind (pos 2)) (h (M.wind (pos 2))))
    (pos (suc k)))
