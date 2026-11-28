{-# OPTIONS --cubical --safe --guardedness #-}
module AuthoredResponseTree where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Bool.Properties using (false≢true; true≢false)
import Cubical.Data.Empty.Base as Empty
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary.Base using (Discrete; yes; no; ¬_)

data Tree {c l} (C : Type c) (L : Type l) : Type (ℓ-max c l) where
  done : L → Tree C L
  ask : C → Tree C L → Tree C L → Tree C L → Tree C L → Tree C L

Word = List (Bool × Bool)

data Observation {c l} (C : Type c) (L : Type l) : Type (ℓ-max c l) where
  question : C → Observation C L
  returned : L → Observation C L
  overrun : Observation C L

private variable
  c l : Level
  C : Type c
  L : Type l

branch : (Bool × Bool) → Tree C L → Tree C L → Tree C L → Tree C L → Tree C L
branch (false , false) ff ft tf tt = ff
branch (false , true)  ff ft tf tt = ft
branch (true  , false) ff ft tf tt = tf
branch (true  , true)  ff ft tf tt = tt

-- The word contains actual answers. A word ending at an ask observes
-- its offer; supplying any additional answer to a return is observable.
observe : Tree C L → Word → Observation C L
observe (done x) [] = returned x
observe (done x) (_ ∷ _) = overrun
observe (ask k ff ft tf tt) [] = question k
observe (ask k ff ft tf tt) (b ∷ w) = observe (branch b ff ft tf tt) w

logs : Tree C L → Tree C L → Type _
logs p q = (w : Word) → observe p w ≡ observe q w

sound : {p q : Tree C L} → p ≡ q → logs p q
sound e w i = observe (e i) w

private
  get-question : C → Observation C L → C
  get-question _ (question k) = k
  get-question k _ = k

  get-return : L → Observation C L → L
  get-return _ (returned x) = x
  get-return x _ = x

  is-question : Observation C L → Bool
  is-question (question _) = true
  is-question _ = false

-- Equality at the empty word provides the root label. Each of the four
-- prefixed subfamilies of words observes precisely one possible future.
complete : {p q : Tree C L} → logs p q → p ≡ q
complete {p = done x} {done y} h = cong done (cong (get-return x) (h []))
complete {p = done x} {ask k e f g j} h = Empty.rec (false≢true (cong is-question (h [])))
complete {p = ask k a b c d} {done y} h = Empty.rec (true≢false (cong is-question (h [])))
complete {p = ask k a b c d} {ask k′ e f g j} h i = ask (get-question k (h [] i))
  (complete {p = a} {e} (λ w → h ((false , false) ∷ w)) i)
  (complete {p = b} {f} (λ w → h ((false , true)  ∷ w)) i)
  (complete {p = c} {g} (λ w → h ((true  , false) ∷ w)) i)
  (complete {p = d} {j} (λ w → h ((true  , true)  ∷ w)) i)

-- Compare the current labels first. At the first disagreeing branch,
-- retain the concrete reply that reaches it and the rest of its word.
distinguish : Discrete C → Discrete L → (p q : Tree C L) →
  (p ≡ q) ⊎ (Σ[ w ∈ Word ] ¬ (observe p w ≡ observe q w))
distinguish qc ql (done x) (done y) with ql x y
... | yes h = inl (cong done h)
... | no apart = inr ([] , λ e → apart (cong (get-return x) e))
distinguish qc ql (done x) (ask k e f g j) = inr ([] , λ h → false≢true (cong is-question h))
distinguish qc ql (ask k a b c d) (done y) = inr ([] , λ h → true≢false (cong is-question h))
distinguish qc ql (ask k a b c d) (ask k′ e f g j) with qc k k′
... | no apart = inr ([] , λ h → apart (cong (get-question k) h))
... | yes root with distinguish qc ql a e | distinguish qc ql b f
                  | distinguish qc ql c g | distinguish qc ql d j
...   | inr (w , h) | _ | _ | _ = inr (((false , false) ∷ w) , h)
...   | inl _ | inr (w , h) | _ | _ = inr (((false , true) ∷ w) , h)
...   | inl _ | inl _ | inr (w , h) | _ = inr (((true , false) ∷ w) , h)
...   | inl _ | inl _ | inl _ | inr (w , h) = inr (((true , true) ∷ w) , h)
...   | inl p | inl q | inl r | inl s = inl (λ i → ask (root i) (p i) (q i) (r i) (s i))
