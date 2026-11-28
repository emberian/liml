{-# OPTIONS --cubical --safe --guardedness #-}
module ChartUniqueTail where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; _+_)
open import Cubical.Data.Int.Properties using (·IdR; ·sucℤ; inj-z+)
open import ChartProofTailData using (Tail; constant; slope; apply)

-- The identically zero policy is both constant and linear. Reserve a
-- single tag for it so complete canonical wire dictionaries compare by
-- syntax, including those independently prepared by two vats.
normalize : Tail → Tail
normalize (constant z) = constant z
normalize (slope (pos zero)) = constant (pos zero)
normalize (slope (pos (suc n))) = slope (pos (suc n))
normalize (slope (negsuc n)) = slope (negsuc n)

sound : (d : Tail) (k : ℕ) → apply (normalize d) k ≡ apply d k
sound (constant z) _ = refl
sound (slope (pos zero)) _ = refl
sound (slope (pos (suc n))) _ = refl
sound (slope (negsuc n)) _ = refl

idempotent : (d : Tail) → normalize (normalize d) ≡ normalize d
idempotent (constant z) = refl
idempotent (slope (pos zero)) = refl
idempotent (slope (pos (suc n))) = refl
idempotent (slope (negsuc n)) = refl

private
  mixed : (c m : ℤ) → ((k : ℕ) → apply (constant c) k ≡ apply (slope m) k) →
    normalize (constant c) ≡ normalize (slope m)
  mixed c m h = cong constant (one ∙ sym no-change) ∙ cong (λ z → normalize (slope z)) no-change
    where
    one : c ≡ m
    one = h zero ∙ ·IdR m

    no-change : pos zero ≡ m
    no-change = inj-z+ {z = c}
      (h (suc zero) ∙ ·sucℤ m (pos (suc zero)) ∙ cong (_+ m) (sym (h zero)))

ext : (d e : Tail) → ((k : ℕ) → apply d k ≡ apply e k) → normalize d ≡ normalize e
ext (constant c) (constant e) h = cong constant (h zero)
ext (constant c) (slope m) h = mixed c m h
ext (slope m) (constant c) h = sym (mixed c m (λ k → sym (h k)))
ext (slope m) (slope n) h = cong (λ z → normalize (slope z)) (sym (·IdR m) ∙ h zero ∙ ·IdR n)
