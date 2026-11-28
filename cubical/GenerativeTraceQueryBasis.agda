{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeTraceQueryBasis where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Bool.Properties using (true≢false; false≢true)
open import Cubical.Data.Empty.Base using (⊥; rec)
open import Cubical.Data.List.Base using (List; []; _∷_; map; length)
open import Cubical.Data.Maybe.Base using (nothing; map-Maybe)
open import Cubical.Data.Maybe.Properties using (just-inj)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Properties using (discreteℕ; znots; injSuc)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary.Base using (yes; no)
import GenerativeWireImage as Image
import GenerativeKeyCheckpoint as Key
import GenerativeCompactHistory as Compact
import GenerativeKeyTrace as T
import GenerativeTraceObserver as O
import GenerativePublishedTrace as Pub

-- The four value signatures of the public trace reader. The only admitted
-- argument of trace-count is zero, so it has a single constructor here.
data Query : Type where
  count : Query
  step : ℕ → Query
  child residual : ℕ × ℕ → Query

Answer : Query → Type
Answer count = ℕ
Answer (step _) = Bool × (ℕ × ℕ)
Answer (child _) = O.Readout
Answer (residual _) = O.Readout

ask : (q : Query) → List T.Stop → Answer q
ask count = length
ask (step i) [] = false , (0 , 0)
ask (step zero) (s ∷ _) = true , (length (T.Stop.occurrence s) , length (T.Stop.stored s))
ask (step (suc i)) (_ ∷ ss) = ask (step i) ss
ask (child ij) ss = O.trace-child ij ss
ask (residual ij) [] = false , 0
ask (residual (zero , j)) (s ∷ _) = O.field-at j (T.Stop.stored s)
ask (residual (suc i , j)) (_ ∷ ss) = ask (residual (i , j)) ss

addresses = map T.Stop.occurrence

private
  address-code : (ss : List T.Stop) →
    Compact.compact ss ≡ map (λ p → Compact.at p nothing) (addresses ss)
  address-code [] = refl
  address-code (s ∷ ss) = cong (Compact.at (T.Stop.occurrence s) nothing ∷_) (address-code ss)

-- Syntactic order on two indices, also serving as an induction principle
-- for the minimality certificate of the first separating observation.
data Earlier : ℕ → ℕ → Type where
  zero-before : ∀ {n} → Earlier 0 (suc n)
  under : ∀ {i j} → Earlier i j → Earlier (suc i) (suc j)

private
  record WordDiff (xs ys : List ℕ) : Type where
    constructor word-diff
    field
      at : ℕ
      different : O.field-at at xs ≡ O.field-at at ys → ⊥
      before : (j : ℕ) → Earlier j at → O.field-at j xs ≡ O.field-at j ys

  words : (xs ys : List ℕ) → (xs ≡ ys) ⊎ WordDiff xs ys
  words [] [] = inl refl
  words [] (_ ∷ ys) = inr (word-diff 0 (λ eq → false≢true (cong fst eq)) (λ _ ()))
  words (_ ∷ xs) [] = inr (word-diff 0 (λ eq → true≢false (cong fst eq)) (λ _ ()))
  words (x ∷ xs) (y ∷ ys) with discreteℕ x y
  ... | no ne = inr (word-diff 0 (λ eq → ne (cong snd eq)) (λ _ ()))
  ... | yes same with words xs ys
  ...   | inl tail = inl (cong₂ _∷_ same tail)
  ...   | inr (word-diff j ne past) =
      inr (word-diff (suc j) ne λ { zero zero-before → cong (true ,_) same
                                   ; (suc k) (under earlier) → past k earlier })

record CellDiff (ss ts : List T.Stop) : Type where
  constructor cell-diff
  field
    row column : ℕ
    different : ask (child (row , column)) ss ≡ ask (child (row , column)) ts → ⊥
    rows-before : (i j : ℕ) → Earlier i row → ask (child (i , j)) ss ≡ ask (child (i , j)) ts
    columns-before : (j : ℕ) → Earlier j column →
      ask (child (row , j)) ss ≡ ask (child (row , j)) ts

private
  rows : (ss ts : List T.Stop) → length ss ≡ length ts →
    (addresses ss ≡ addresses ts) ⊎ CellDiff ss ts
  rows [] [] eq = inl refl
  rows [] (_ ∷ _) eq = rec (znots eq)
  rows (_ ∷ _) [] eq = rec (znots (sym eq))
  rows (s ∷ ss) (t ∷ ts) eq with words (T.Stop.occurrence s) (T.Stop.occurrence t)
  ... | inr (word-diff j ne past) = inr (cell-diff 0 j ne (λ _ _ ()) past)
  ... | inl head with rows ss ts (injSuc eq)
  ...   | inl tail = inl (cong₂ _∷_ head tail)
  ...   | inr (cell-diff i j ne ri cj) =
      inr (cell-diff (suc i) j ne
        (λ { zero k zero-before → cong (O.field-at k) head ; (suc h) k (under e) → ri h k e }) cj)

module At {im} (o : Image.Origin im) where
  module H = Pub.Source o

  address-recover : (a b : H.Authored) → addresses (fst a) ≡ addresses (fst b) → a ≡ b
  address-recover a b eq = H.recover a b (cong Pub.view
    (just-inj _ _ (sym (Compact.recover-stops (snd (snd a)))
      ∙ cong (λ ps → map-Maybe Compact.Expansion.stops (Compact.expand (Key.original-key o) ps))
          (address-code (fst a) ∙ cong (map (λ p → Compact.at p nothing)) eq ∙ sym (address-code (fst b)))
      ∙ Compact.recover-stops (snd (snd b)))))

  data Result (a b : H.Authored) : Type where
    same : a ≡ b → Result a b
    count-diff : (ask count (fst a) ≡ ask count (fst b) → ⊥) → Result a b
    first-child : ask count (fst a) ≡ ask count (fst b) → CellDiff (fst a) (fst b) → Result a b

  compare : (a b : H.Authored) → Result a b
  compare a b with discreteℕ (ask count (fst a)) (ask count (fst b))
  ... | no ne = count-diff ne
  ... | yes eq with rows (fst a) (fst b) eq
  ...   | inl agreed = same (address-recover a b agreed)
  ...   | inr diff = first-child eq diff

  query-or-equality : (a b : H.Authored) → (a ≡ b) ⊎
    (Σ[ q ∈ Query ] (ask q (fst a) ≡ ask q (fst b) → ⊥))
  query-or-equality a b with compare a b
  ... | same eq = inl eq
  ... | count-diff ne = inr (count , ne)
  ... | first-child _ (cell-diff i j ne _ _) = inr (child (i , j) , ne)

  reflects : (a b : H.Authored) → ask count (fst a) ≡ ask count (fst b) →
    ((ij : ℕ × ℕ) → ask (child ij) (fst a) ≡ ask (child ij) (fst b)) → a ≡ b
  reflects a b n cells with compare a b
  ... | same eq = eq
  ... | count-diff ne = rec (ne n)
  ... | first-child _ (cell-diff i j ne _ _) = rec (ne (cells (i , j)))

  -- Other public answers, including the exact residual read at any position,
  -- then agree as a consequence of having recovered the actual authored run.
  other-answers : (a b : H.Authored) → ask count (fst a) ≡ ask count (fst b) →
    ((ij : ℕ × ℕ) → ask (child ij) (fst a) ≡ ask (child ij) (fst b)) →
    (q : Query) → ask q (fst a) ≡ ask q (fst b)
  other-answers a b n cells q = cong (λ s → ask q (fst s)) (reflects a b n cells)
