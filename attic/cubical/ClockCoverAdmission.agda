{-# OPTIONS --cubical --safe --guardedness #-}
module ClockCoverAdmission where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; -_)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Empty.Base using (⊥)
import ClockCoverPolicy as Maps
import ChartProofTransformer as E
import ChartProofComparison as Solver
import ChartTableComparison as Check
import CertifiedClockProgramRequest as M
import ResidentChartProofEditor as Vat
import ReflectedClockCoalescence as C

-- The receiver can obtain the degree from a separate vat. Its witness
-- must refer to this actual pointed map. The numeric search never
-- normalizes that map or tries to enumerate its future proof receipts.
module Audit (editor : E.Program) (m : Maps.Map) (d : ℤ) (verified : Maps.degree m ≡ d) where
  before = E.compose (Maps.probe d) editor
  after = E.compose editor (Maps.probe d)
  limit = Solver.search-limit before after

  May : M.Receipt → Type₁
  May r = C.Merge.Regrafts (Vat.sheet before r) (Vat.sheet after r)

  at-every-cut : Maps.Agrees (E.eval editor) m → (r : M.Receipt) → May r
  at-every-cut law r = Vat.Merge.full before after r r
    (subst (Maps.Swap editor) verified (Maps.inspect editor m law) (M.Receipt.winding r))

  needed : ((r : M.Receipt) → May r) → Maps.Agrees (E.eval editor) m
  needed pay = Maps.install editor m (subst (Maps.Swap editor) (sym verified)
    (λ n → Vat.Merge.requires before after (M.named n) (M.named n) (pay (M.named n))))

  to-law : E.policy before ≡ E.policy after → Maps.Agrees (E.eval editor) m
  to-law eq = Maps.install editor m (subst (Maps.Swap editor) (sym verified) (λ n → cong (λ z → fst z n) eq))

  -- The rejected branch returns an independently consumable proof. Every
  -- smaller positive magnitude can regraft in either order, including
  -- both choices of orientation; the failing point excludes a global law.
  data Verdict : Type₁ where
    granted : Maps.Agrees (E.eval editor) m → ((r : M.Receipt) → May r) → Verdict
    refused : (k : ℕ) → k < limit → (May (M.named (pos (suc k))) → ⊥) →
      ((j : ℕ) → j < k → May (M.named (pos (suc j)))) →
      ((j : ℕ) → j < k → May (M.named (negsuc j))) →
      (Maps.Agrees (E.eval editor) m → ⊥) → Verdict

  decide : Verdict
  decide with Solver.compare before after
  ... | Check.agree eq = granted (to-law eq) (at-every-cut (to-law eq))
  ... | Check.differ k small unequal lower = refused k small denies prior mirrored (λ law → denies (at-every-cut law r))
    where
    r = M.named (pos (suc k))
    denies : May r → ⊥
    denies grant = unequal (Vat.Merge.requires before after r r grant)
    prior : (j : ℕ) → j < k → May (M.named (pos (suc j)))
    prior j lt = Vat.Merge.full before after (M.named (pos (suc j))) (M.named (pos (suc j))) (lower j lt)
    mirrored : (j : ℕ) → j < k → May (M.named (negsuc j))
    mirrored j lt = Vat.Merge.full before after (M.named (negsuc j)) (M.named (negsuc j))
      (E.odd before (pos (suc j)) ∙ cong -_ (lower j lt) ∙ sym (E.odd after (pos (suc j))))
