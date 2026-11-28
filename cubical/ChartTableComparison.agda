{-# OPTIONS --cubical --safe --guardedness #-}
module ChartTableComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (ℤ; pos; _+_)
open import Cubical.Data.Int.Properties using (discreteℤ; inj-z+; inj-+z; ·sucℤ)
open import Cubical.Data.Nat.Base as N using (ℕ; zero; suc)
open import Cubical.Data.Nat.Properties using (max)
open import Cubical.Data.Nat.Order as O using (_≤_; _<_)
open import Cubical.Data.Empty.Base as Empty using (⊥)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Relation.Nullary.Base using (Dec; yes; no)
open import ChartProofTailData

Below : ∀ {A : Type} (t u : ℕ → A) → ℕ → Type
Below t u n = (k : ℕ) → k < n → t k ≡ u k

-- The negative branch includes the least distinguishing input and the
-- finite bound on the search. Index k is positive winding k+1.
data Check {A : Type} (t u : ℕ → A) (limit : ℕ) (Goal : Type) : Type where
  agree : Goal → Check t u limit Goal
  differ : (k : ℕ) → k < limit → (t k ≡ u k → ⊥) →
    Below t u k → Check t u limit Goal

map-agreement : ∀ {X : Type} {t u : ℕ → X} {limit A B} → (A → B) → Check t u limit A → Check t u limit B
map-agreement f (agree x) = agree (f x)
map-agreement f (differ k bounded neq smaller) = differ k bounded neq smaller

scan : ∀ {A : Type} → ((x y : A) → Dec (x ≡ y)) →
  (t u : ℕ → A) (n : ℕ) → Check t u n (Below t u n)
scan dec t u zero = agree (λ k k<0 → Empty.rec (O.¬-<-zero k<0))
scan dec t u (suc n) with scan dec t u n
... | differ k lt neq earlier = differ k (O.≤-suc lt) neq earlier
... | agree before with dec (t n) (u n)
...   | no neq = differ n O.≤-refl neq before
...   | yes at-n = agree extend
  where
  extend : Below t u (suc n)
  extend k lt with O.<-split lt
  ... | inl earlier = before k earlier
  ... | inr is-n = subst (λ j → t j ≡ u j) (sym is-n) at-n

private
  change : Tail → ℤ
  change (constant _) = pos zero
  change (slope c) = c

  advances : (s : Tail) (k : ℕ) → apply s (suc k) ≡ apply s k + change s
  advances (constant _) _ = refl
  advances (slope c) k = ·sucℤ c (pos (suc k))

-- Equality at two consecutive positive windings identifies the signed
-- increment by additive cancellation. Cancelling that same increment
-- steps back to zero: the result also determines both tails below n.
two-samples-global : (s t : Tail) (n : ℕ) → apply s n ≡ apply t n →
  apply s (suc n) ≡ apply t (suc n) → (k : ℕ) → apply s k ≡ apply t k
two-samples-global s t n sample next = later
  where
  increment : change s ≡ change t
  increment = inj-z+ {z = apply s n}
    (sym (advances s n) ∙ next ∙ advances t n ∙ cong (_+ change t) (sym sample))

  back : (k : ℕ) → apply s k ≡ apply t k → apply s zero ≡ apply t zero
  back zero eq = eq
  back (suc k) eq = back k (inj-+z {z = change s}
    (sym (advances s k) ∙ eq ∙ advances t k ∙ cong (apply t k +_) (sym increment)))

  later : (k : ℕ) → apply s k ≡ apply t k
  later zero = back n sample
  later (suc k) = advances s k ∙ cong₂ _+_ (later k) increment ∙ sym (advances t k)

two-samples : (s t : Tail) (n : ℕ) → apply s n ≡ apply t n →
  apply s (suc n) ≡ apply t (suc n) → (k : ℕ) → n ≤ k → apply s k ≡ apply t k
two-samples s t n sample next k _ = two-samples-global s t n sample next k

limit : ∀ {t u} → Bound t → Bound u → ℕ
limit a b = suc (suc (max (cut a) (cut b)))

compare : ∀ {t u} (a : Bound t) (b : Bound u) → Check t u (limit a b) (t ≡ u)
compare {t} {u} a b = map-agreement (λ samples → funExt (extend samples))
  (scan discreteℤ t u (limit a b))
  where
  n = max (cut a) (cut b)

  point : Below t u (suc (suc n)) → (k : ℕ) → n ≤ k → k < suc (suc n) →
    apply (tail a) k ≡ apply (tail b) k
  point samples k nk inside = sym (agrees a k (O.≤-trans O.left-≤-max nk)) ∙
    samples k inside ∙ agrees b k (O.≤-trans O.right-≤-max nk)

  extend : Below t u (suc (suc n)) → (k : ℕ) → t k ≡ u k
  extend samples k with O.splitℕ-< k n
  ... | inl before = samples k (O.≤-suc (O.≤-suc before))
  ... | inr after = agrees a k (O.≤-trans O.left-≤-max after) ∙
    two-samples-global (tail a) (tail b) n (point samples n O.≤-refl O.≤-sucℕ)
      (point samples (suc n) O.≤-sucℕ O.≤-refl) k ∙
    sym (agrees b k (O.≤-trans O.right-≤-max after))
