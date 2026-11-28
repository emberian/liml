{-# OPTIONS --cubical --safe --guardedness #-}
module ChartProofPreimage where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty.Base as Empty using (⊥)
open import Cubical.Data.Maybe using (Maybe; just; nothing; just-inj; ¬nothing≡just)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; predℕ; _·_; _+_)
open import Cubical.Data.Nat.Mod using (quotient_/_; zero-charac-gen; ≡remainder+quotient)
open import Cubical.Data.Nat.Properties using (discreteℕ; inj-sm·; ·-comm; +-zero)
open import Cubical.Relation.Nullary.Base using (yes; no)

private
  index : ℕ → ℕ → ℕ
  index m k = k + m · suc k

  -- Events store positive magnitude minus one. Divide the actual
  -- magnitude, then remove one; the caller checks that it was exact.
  candidate : ℕ → ℕ → ℕ
  candidate m j = predℕ (quotient (suc j) / (suc m))

  exact : (m k : ℕ) → candidate m (index m k) ≡ k
  exact m k = cong predℕ (cong (λ n → quotient n / suc m) (·-comm (suc m) (suc k))
    ∙ quotient-multiple (suc k))
    where
    quotient-multiple : (n : ℕ) → quotient (n · suc m) / suc m ≡ n
    quotient-multiple n = inj-sm· {m = m} (cong (_+ (suc m · quotient (n · suc m) / suc m))
      (sym (zero-charac-gen (suc m) n)) ∙ ≡remainder+quotient (suc m) (n · suc m) ∙ ·-comm n (suc m))

-- Positive slopes are injective. A single outer event produces one
-- candidate or none; no intervening winding is interpreted as an event.
preimage : ℕ → ℕ → Maybe ℕ
preimage zero j = just j
preimage (suc m) j with discreteℕ j (index (suc m) (candidate (suc m) j))
... | yes _ = just (candidate (suc m) j)
... | no _ = nothing

sound : (m j : ℕ) {k : ℕ} → preimage m j ≡ just k → j ≡ k + m · suc k
sound zero j {k} hit = just-inj j k hit ∙ sym (+-zero k)
sound (suc m) j {k} hit with discreteℕ j (index (suc m) (candidate (suc m) j))
... | yes at-index = at-index ∙ cong (index (suc m)) (just-inj _ k hit)
... | no _ = Empty.rec (¬nothing≡just hit)

complete : (m j : ℕ) {k : ℕ} → j ≡ k + m · suc k → preimage m j ≡ just k
complete zero j {k} eq = cong just (eq ∙ +-zero k)
complete (suc m) j {k} eq with discreteℕ j (index (suc m) (candidate (suc m) j))
... | yes _ = cong just (cong (candidate (suc m)) eq ∙ exact (suc m) k)
... | no miss = Empty.rec (miss (eq ∙ cong (index (suc m)) (sym (cong (candidate (suc m)) eq ∙ exact (suc m) k))))
