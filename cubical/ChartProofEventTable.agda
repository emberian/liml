{-# OPTIONS --cubical --safe --guardedness #-}
module ChartProofEventTable where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Int.Base using (ℤ)
open import Cubical.Data.List.Base using (List; []; _∷_; map)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Nat.Properties using (discreteℕ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Relation.Nullary.Base using (yes; no)
import CircleChartPolicy as C
import ChartProofTransformer as P
open import ChartProofTailData using (Tail; apply)
open import ChartProofSparseData using (Support; events; fallback; outside)

-- A finite value dictionary can cross the vat boundary independently
-- of the syntax that contributed its events.
record Table : Type where
  constructor entries
  field
    default : Tail
    rows : List (ℕ × ℤ)
open Table public

private
  find : List (ℕ × ℤ) → ℤ → ℕ → ℤ
  find [] d _ = d
  find ((j , v) ∷ rest) d k with discreteℕ j k
  ... | yes _ = v
  ... | no _ = find rest d k

lookup : Table → ℕ → ℤ
lookup (entries d rs) k = find rs (apply d k) k

policy : Table → C.Policies
policy z = invEq C.tables (lookup z)

save : ∀ {t} → Support t → Table
save {t} s = entries (fallback s) (map (λ j → j , t j) (events s))

private
  recover : ∀ (t : ℕ → ℤ) js d k → ((P.member k js → ⊥) → t k ≡ d) →
    find (map (λ j → j , t j) js) d k ≡ t k
  recover t [] d k absent = sym (absent (λ ()))
  recover t (j ∷ js) d k absent with discreteℕ j k
  ... | yes match = cong t match
  ... | no miss = recover t js d k (λ absent′ → absent (λ { (inl p) → miss (sym p) ; (inr h) → absent′ h }))

restores : ∀ {t} (s : Support t) → lookup (save s) ≡ t
restores {t} s = funExt (λ k → recover t (events s) (apply (fallback s) k) k (outside s k))

reinstall : (q : C.Policies) (s : Support (fst C.tables q)) → policy (save s) ≡ q
reinstall q s = cong (invEq C.tables) (restores s) ∙ retEq C.tables q
