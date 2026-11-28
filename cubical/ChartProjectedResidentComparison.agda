{-# OPTIONS --cubical --safe --guardedness #-}
module ChartProjectedResidentComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Bool.Base using (_≟_)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Empty.Base as Empty using (⊥)
open import Cubical.Relation.Nullary.Base using (Dec; yes; no)
import CircleChartPolicy as Chart
import ChartProofTransformer as P
import ChartProofComparison as Full
import ChartProofResidentComparison as Resident
import ChartProjectedComparison as Proj
import ChartTableComparison as Table
import CertifiedClockProgramRequest as M
import CertifiedChartProgramRequest as Wire
import ResidentChartProofEditor as E
import ReflectedClockCoalescence as C
import RequestClockSheetGrowth as G
import ClockProofWire as Z
import ClockProofWireMachine as Bits

module Observation (p q : P.Program) where
  Project : M.Receipt → M.Receipt → Type
  Project r s = C.projected (E.sheet p r) ≡ C.projected (E.sheet q s)

  record Agreement : Type where
    field
      visible : Proj.OnAllWindings p q
      aligned : (r s : M.Receipt) → M.Receipt.winding r ≡ M.Receipt.winding s → Project r s
      recharted : (e : Chart.Chart) (r s : M.Receipt) →
        M.Receipt.winding s ≡ Chart.induced e (M.Receipt.winding r) → Project r s

  compatible : Proj.OnAllWindings p q → Agreement
  Agreement.visible (compatible h) = h
  Agreement.aligned (compatible h) r s e = E.Merge.project p q r s
    (h (M.Receipt.winding r) ∙ cong (λ z → G.odd (P.eval q z)) e)
  Agreement.recharted (compatible h) e r s align = E.Merge.project p q r s
    (h n ∙ sym (Proj.orientation-invariant e (P.eval q n)) ∙ sym (cong G.odd (snd (P.policy q) e n))
      ∙ cong (λ j → G.odd (P.eval q j)) (sym align))
    where n = M.Receipt.winding r

  module At (k : ℕ) where
    module F = Resident.Observation.At p q k
    open F using (receipt; left; right)

    record Refusal : Type₁ where
      field
        full : F.Refusal
        no-projection : Project receipt receipt → ⊥
        packet : Wire.machine (Wire.merge p receipt q receipt) ≡
          4 ∷ Z.zig left ∷ Z.zig right ∷ 0 ∷ 0 ∷ []

    refuse : (G.odd left ≡ G.odd right → ⊥) → Refusal
    refuse neq = record
      { full = rejected
      ; no-projection = λ same → neq (E.Merge.project-requires p q receipt receipt same)
      ; packet = F.Refusal.packet rejected ∙
          cong (λ bit → 4 ∷ Z.zig left ∷ Z.zig right ∷ 0 ∷ bit ∷ []) (zero-bit (G.odd left ≟ G.odd right))
      }
      where
      rejected = F.refuse (λ e → neq (cong G.odd e))

      zero-bit : (d : Dec (G.odd left ≡ G.odd right)) → Bits.bit d ≡ 0
      zero-bit (yes yes-path) = Empty.rec (neq yes-path)
      zero-bit (no _) = refl

  data Outcome : Type₁ where
    interchangeable : Agreement → Outcome
    separated : (k : ℕ) → k < Full.search-limit p q →
      Table.Below (Proj.visible p) (Proj.visible q) k → At.Refusal k → Outcome

separate : (p q : P.Program) → Observation.Outcome p q
separate p q with Proj.compare p q
... | Table.agree h = Observation.interchangeable (Observation.compatible p q h)
... | Table.differ k bounded neq earlier =
  Observation.separated k bounded earlier (Observation.At.refuse p q k neq)
