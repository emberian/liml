{-# OPTIONS --cubical --safe --guardedness #-}
module ChartProofSparseCompiler where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; _·_; -_)
open import Cubical.Data.Int.Properties using (negsuc·pos)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; length)
open import Cubical.Data.List.Properties using (length++)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import Cubical.Data.Maybe.Properties using (just-inj; ¬nothing≡just)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤SumLeft; ≤-suc; ≤-trans; ≤-+-≤; ≤-refl; suc-≤-suc)
open import Cubical.Data.Nat.Properties using (discreteℕ; znots; injSuc)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Relation.Nullary.Base using (yes; no)
import ClockProofTransformer as U
import ChartProofTransformer as P
open import ChartProofTailData using (Tail; constant; slope; apply)
open import ChartProofSparseData
open import ChartProofTailAction

private
  Mem = P.member

  left : ∀ {k} xs {ys} → Mem k xs → Mem k (xs ++ ys)
  left [] ()
  left (j ∷ xs) (inl p) = inl p
  left (j ∷ xs) (inr p) = inr (left xs p)

  right : ∀ {k} xs {ys} → Mem k ys → Mem k (xs ++ ys)
  right [] p = p
  right (j ∷ xs) p = inr (right xs p)

  guard : ∀ m f g k → (m ≡ suc k → ⊥) → P.table (P.at m f g) k ≡ P.table g k
  guard m f g k miss with discreteℕ m (suc k)
  ... | yes e = Empty.rec (miss e)
  ... | no _ = refl

-- This structural upper bound depends on the number of guard sites.
-- At a singleton only its one selected value is needed, whatever the
-- structure of that guard's first branch.
guard-bound : P.Program → ℕ
guard-bound (P.linear _) = 0
guard-bound (P.set _) = 0
guard-bound (P.at zero f g) = guard-bound g
guard-bound (P.at (suc m) f g) = suc (guard-bound g)
guard-bound (P.compose f g) = guard-bound f + guard-bound g

module Compiler (preimage : ℕ → ℕ → Maybe ℕ)
  (complete : ∀ m j k → j ≡ index m k → preimage m j ≡ just k) where
  private
    keep : Maybe ℕ → List ℕ → List ℕ
    keep nothing ks = ks
    keep (just j) ks = j ∷ ks

    retained : ∀ {k} (p : Maybe ℕ) ks → p ≡ just k → Mem k (keep p ks)
    retained (just j) ks eq = inl (sym (just-inj _ _ eq))
    retained nothing ks eq = Empty.rec (¬nothing≡just eq)

    older : ∀ {k} p ks → Mem k ks → Mem k (keep p ks)
    older nothing ks r = r
    older (just _) ks r = inr r

    origins : ℕ → List ℕ → List ℕ
    origins m [] = []
    origins m (j ∷ js) = keep (preimage m j) (origins m js)

    inherited : ∀ m k js → Mem (index m k) js → Mem k (origins m js)
    inherited m k [] ()
    inherited m k (j ∷ js) (inl eq) = retained (preimage m j) (origins m js) (complete m j k (sym eq))
    inherited m k (j ∷ js) (inr p) = older (preimage m j) _ (inherited m k js p)

    positive : ∀ g (B : Support (P.table g)) m k → (Mem k (origins m (events B)) → ⊥) →
      P.eval g (pos (suc m) · pos (suc k)) ≡ apply (stretch m (fallback B)) k
    positive g B m k absent = cong (P.eval g) (product m k)
      ∙ outside B (index m k) (λ in-outer → absent (inherited m k (events B) in-outer))
      ∙ scaled m k (fallback B)

    negative : ∀ g (B : Support (P.table g)) m k → (Mem k (origins m (events B)) → ⊥) →
      P.eval g (negsuc m · pos (suc k)) ≡ apply (neg (stretch m (fallback B))) k
    negative g B m k absent = cong (P.eval g) (negsuc·pos m (suc k))
      ∙ P.odd g (pos (suc m) · pos (suc k))
      ∙ cong -_ (positive g B m k absent) ∙ negate (stretch m (fallback B)) k

    after : ∀ f g → Support (P.table f) → Support (P.table g) → Support (P.table (P.compose f g))
    after f g (supported xs (constant c) ok) B = supported xs (constant (P.eval g c))
      (λ k miss → cong (P.eval g) (ok k miss))
    after f g (supported xs (slope (pos zero)) ok) B = supported xs (constant (P.eval g (pos zero)))
      (λ k miss → cong (P.eval g) (ok k miss))
    after f g (supported xs (slope (pos (suc m))) ok) B = supported
      (xs ++ origins m (events B)) (stretch m (fallback B))
      (λ k miss → cong (P.eval g) (ok k (λ p → miss (left xs p)))
        ∙ positive g B m k (λ p → miss (right xs p)))
    after f g (supported xs (slope (negsuc m)) ok) B = supported
      (xs ++ origins m (events B)) (neg (stretch m (fallback B)))
      (λ k miss → cong (P.eval g) (ok k (λ p → miss (left xs p)))
        ∙ negative g B m k (λ p → miss (right xs p)))

  compile : (p : P.Program) → Support (P.table p)
  compile (P.linear f) = supported [] (slope (U.score f)) (λ _ _ → refl)
  compile (P.set c) = supported [] (constant c) (λ _ _ → refl)
  compile (P.at zero f g) = supported (events B) (fallback B)
    (λ k miss → guard zero f g k znots ∙ outside B k miss)
    where B = compile g
  compile (P.at (suc j) f g) = supported (j ∷ events B) (fallback B)
    (λ k miss → guard (suc j) f g k (λ e → miss (inl (sym (injSuc e))))
      ∙ outside B k (λ e → miss (inr e)))
    where B = compile g
  compile (P.compose f g) = after f g (compile f) (compile g)


  private
    keep-bound : ∀ p ks → length (keep p ks) ≤ suc (length ks)
    keep-bound nothing ks = ≤-suc ≤-refl
    keep-bound (just _) ks = ≤-refl

    origins-bound : ∀ m js → length (origins m js) ≤ length js
    origins-bound m [] = ≤-refl
    origins-bound m (j ∷ js) = ≤-trans (keep-bound (preimage m j) (origins m js))
      (suc-≤-suc (origins-bound m js))

    combined : ∀ m xs ys → length (xs ++ origins m ys) ≤ length xs + length ys
    combined m xs ys = subst (_≤ length xs + length ys) (sym (length++ xs (origins m ys)))
      (≤-+-≤ ≤-refl (origins-bound m ys))

    after-bound : ∀ f g (A : Support (P.table f)) (B : Support (P.table g)) →
      length (events (after f g A B)) ≤ length (events A) + length (events B)
    after-bound f g (supported xs (constant _) ok) B = ≤SumLeft
    after-bound f g (supported xs (slope (pos zero)) ok) B = ≤SumLeft
    after-bound f g (supported xs (slope (pos (suc m))) ok) B = combined m xs (events B)
    after-bound f g (supported xs (slope (negsuc m)) ok) B = combined m xs (events B)

  size : (p : P.Program) → length (events (compile p)) ≤ guard-bound p
  size (P.linear f) = ≤-refl
  size (P.set c) = ≤-refl
  size (P.at zero f g) = size g
  size (P.at (suc m) f g) = suc-≤-suc (size g)
  size (P.compose f g) = ≤-trans (after-bound f g (compile f) (compile g))
    (≤-+-≤ (size f) (size g))
