{-# OPTIONS --cubical --safe --guardedness #-}
module ChartProofResidentComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Int.Properties using (discreteℤ)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Empty.Base as Empty using (⊥)
open import Cubical.Relation.Nullary.Base using (Dec; yes; no)
import ChartProofTransformer as P
import ChartProofComparison as Proof
import ChartTableComparison as Table
import CertifiedClockProgramRequest as M
import CertifiedChartProgramRequest as Wire
import ResidentChartProofEditor as E
import ReflectedRequestClockSheetSource as S
import ReflectedRequestClockSheets as Sheet
import RequestClockSheets as R
import ReflectedClockCoalescence as C
import ClockProofWire as Z
import ClockProofWireMachine as Bits

private
  rejects : ∀ {A : Type} (d : Dec A) → (A → ⊥) → Bits.bit d ≡ 0
  rejects (no _) _ = refl
  rejects (yes x) no-x = Empty.rec (no-x x)

  delivered : ∀ {Δ} → S.M.Env Δ → P.Program → M.Receipt → ℤ
  delivered {Δ} δ p r = R.read-delivery (Sheet.install (S.M.val (E.resume {Δ} p r) δ))

module Observation (p q : P.Program) where
  Merge : M.Receipt → M.Receipt → Type₁
  Merge r s = C.Merge.Regrafts (E.sheet p r) (E.sheet q s)

  record Agreement : Type₁ where
    field
      policy : P.policy p ≡ P.policy q
      merge : (r s : M.Receipt) → M.Receipt.winding r ≡ M.Receipt.winding s → Merge r s

  compatible : P.policy p ≡ P.policy q → Agreement
  compatible h = record { policy = h ; merge = both }
    where
    both : (r s : M.Receipt) → M.Receipt.winding r ≡ M.Receipt.winding s → Merge r s
    both r s e = E.Merge.full p q r s
      (cong (λ policy → fst policy (M.Receipt.winding r)) h ∙ cong (P.eval q) e)

  module At (k : ℕ) where
    receipt : M.Receipt
    receipt = M.named (pos (suc k))

    left = P.table p k
    right = P.table q k

    -- The last packet bit still records precisely what survives the
    -- specific reply-space growth. A full refusal can coexist with a
    -- successful comparison at that projection.
    record Refusal : Type₁ where
      field
        outputs-differ : left ≡ right → ⊥
        no-regraft : Merge receipt receipt → ⊥
        no-equal-callback : ∀ {Γ Δ} (γ : S.M.Env Γ) (δ : S.M.Env Δ) →
          delivered γ p receipt ≡ delivered δ q receipt → ⊥
        packet : Wire.machine (Wire.merge p receipt q receipt) ≡
          4 ∷ Z.zig left ∷ Z.zig right ∷ 0 ∷ Bits.projected-bit left right ∷ []

    refuse : (left ≡ right → ⊥) → Refusal
    Refusal.outputs-differ (refuse neq) = neq
    Refusal.no-regraft (refuse neq) w = neq (E.Merge.requires p q receipt receipt w)
    Refusal.no-equal-callback (refuse neq) γ δ h =
      neq (sym (E.callback γ p receipt) ∙ h ∙ E.callback δ q receipt)
    Refusal.packet (refuse neq) = Wire.Gate.answers p q receipt receipt ∙
      cong (λ full → 4 ∷ Z.zig left ∷ Z.zig right ∷ full ∷ Bits.projected-bit left right ∷ [])
        (rejects (discreteℤ left right) neq)

  data Outcome : Type₁ where
    interchangeable : Agreement → Outcome
    separated : (k : ℕ) → k < Proof.search-limit p q →
      Table.Below (P.table p) (P.table q) k → At.Refusal k → Outcome

separate : (p q : P.Program) → Observation.Outcome p q
separate p q with Proof.compare p q
... | Table.agree h = Observation.interchangeable (Observation.compatible p q h)
... | Table.differ k bounded neq earlier =
  Observation.separated k bounded earlier (Observation.At.refuse p q k neq)
