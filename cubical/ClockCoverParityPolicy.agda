{-# OPTIONS --cubical --safe --guardedness #-}
module ClockCoverParityPolicy where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; false; true; not)
open import Cubical.Data.Bool.Properties using (notnot)
open import Cubical.Data.Int.Base using (ℤ; pos; -_; _·_; abs)
open import Cubical.Data.Int.Properties using (abs-; abs·; injPos)
open import Cubical.Data.Nat.Base as N using (ℕ; zero; suc)
open import Cubical.Data.Nat.Properties using (·-suc; znots)
open import Cubical.Data.Empty.Base using (⊥)
import CircleChartPolicy as Chart
import ClockCoverPolicy as M
import ClockCoverRigidity as Rigidity
import ChartProofTransformer as E

-- A total computable editor may take advantage of a periodic observation
-- unavailable to the four-constructor finite chart language. It spends the
-- peer's actual winding only when its magnitude is odd.
private
  odd : ℕ → Bool
  odd zero = false
  odd (suc n) = not (odd n)

  triple : (n : ℕ) → odd (3 N.· n) ≡ odd n
  triple zero = refl
  triple (suc n) = cong odd (·-suc 3 n) ∙ notnot (not (odd (3 N.· n))) ∙ cong not (triple n)

  keep : Bool → ℤ → ℤ
  keep false _ = pos 0
  keep true z = z

  signed : (b : Bool) (z : ℤ) → keep b (- z) ≡ - keep b z
  signed false n = refl
  signed true n = refl

  scaled : (b : Bool) (z : ℤ) → keep b (pos 3 · z) ≡ pos 3 · keep b z
  scaled false z = refl
  scaled true z = refl

edit : ℤ → ℤ
edit n = keep (odd (abs n)) n

charts : Chart.Covariant edit
charts = Chart.covariant edit λ n → cong (λ k → keep (odd k) (- n)) (abs- n) ∙ signed (odd (abs n)) n

triple-bill : M.Bill edit (pos 3)
triple-bill n = cong (λ b → keep b (pos 3 · n)) (cong odd (abs· (pos 3) n) ∙ triple (abs n))
  ∙ scaled (odd (abs n)) n

double-refused : M.Bill edit (pos 2) → ⊥
double-refused h = znots (injPos (h (pos 1)))

admits-three : M.Agrees edit (M.wind (pos 3))
admits-three = M.pay edit (M.wind (pos 3)) (subst (M.Bill edit) (sym (M.count (pos 3))) triple-bill)

refuses-two : M.Agrees edit (M.wind (pos 2)) → ⊥
refuses-two h = double-refused (subst (M.Bill edit) (M.count (pos 2)) (M.require edit (M.wind (pos 2)) h))

-- This periodic editor has finite computing code in Agda. The finite
-- chart grammar's exact global image excludes it even up to policy equality.
unavailable : (f : E.Program) → ((n : ℤ) → E.eval f n ≡ edit n) → ⊥
unavailable f same = refuses-two ((subst M.All eq
  (Rigidity.Expanding.Editor.universal 1 f (subst (λ p → M.Bill p (pos 3)) (sym eq) triple-bill)))
  (M.wind (pos 2)))
  where eq = funExt same
