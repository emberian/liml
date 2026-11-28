{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxWordsHigherAddress where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; length)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (Unit; tt)
import ConversionSyntaxWords as Words
open Words using (Phase; now; past)

data Ref : Type₀ where
  relative : Phase → Ref
  capture : ℕ → Ref

index : Phase → ℕ
index now = zero
index (past k) = suc k

phase : ℕ → Phase
phase zero = now
phase (suc k) = past k

phase-index : (p : Phase) → phase (index p) ≡ p
phase-index now = refl
phase-index (past _) = refl

index-phase : (k : ℕ) → index (phase k) ≡ k
index-phase zero = refl
index-phase (suc _) = refl

-- Slots before the end of live history stay put. All relative slots at
-- or beyond that end skip the entire pool, so missing reads stay missing.
relative-slot : ℕ → ℕ → ℕ → ℕ
relative-slot zero m i = m + i
relative-slot (suc n) m zero = zero
relative-slot (suc n) m (suc i) = suc (relative-slot n m i)

address : ℕ → ℕ → Ref → Phase
address n m (relative p) = phase (relative-slot n m (index p))
address n m (capture k) = phase (n + k)

-- Decoding an address recovers its author when lexical captures are in
-- scope. Relative references may still point beyond the live history.
InRange : ℕ → ℕ → Type₀
InRange zero k = ⊥
InRange (suc m) zero = Unit
InRange (suc m) (suc k) = InRange m k

Valid : ℕ → Ref → Type₀
Valid m (relative _) = Unit
Valid m (capture k) = InRange m k

map-ref : (ℕ → ℕ) → Ref → Ref
map-ref f (relative p) = relative p
map-ref f (capture k) = capture (f k)

private
  older : Ref → Ref
  older (relative p) = relative (past (index p))
  older (capture k) = capture k

  locate-pool : ℕ → ℕ → Ref
  locate-pool zero i = relative (phase i)
  locate-pool (suc m) zero = capture zero
  locate-pool (suc m) (suc i) = map-ref suc (locate-pool m i)

  locate : ℕ → ℕ → ℕ → Ref
  locate zero m i = locate-pool m i
  locate (suc n) m zero = relative now
  locate (suc n) m (suc i) = older (locate n m i)

  beyond-pool : (m i : ℕ) → locate-pool m (m + i) ≡ relative (phase i)
  beyond-pool zero _ = refl
  beyond-pool (suc m) i = cong (map-ref suc) (beyond-pool m i)

  in-pool : ∀ {m k} → InRange m k → locate-pool m k ≡ capture k
  in-pool {zero} ()
  in-pool {suc m} {zero} _ = refl
  in-pool {suc m} {suc i} h = cong (map-ref suc) (in-pool {m} {i} h)

  locate-relative : (n m i : ℕ) → locate n m (relative-slot n m i) ≡ relative (phase i)
  locate-relative zero m i = beyond-pool m i
  locate-relative (suc n) m zero = refl
  locate-relative (suc n) m (suc i) = cong older (locate-relative n m i)
    ∙ cong (λ k → relative (past k)) (index-phase i)

  locate-capture : (n : ℕ) {m k : ℕ} → InRange m k → locate n m (n + k) ≡ capture k
  locate-capture zero {m} {k} h = in-pool {m} {k} h
  locate-capture (suc n) {m} {k} h = cong older (locate-capture n {m} {k} h)

decode : ℕ → ℕ → Phase → Ref
decode n m ph = locate n m (index ph)

decode-address : (n m : ℕ) (r : Ref) → Valid m r → decode n m (address n m r) ≡ r
decode-address n m (relative p) _ = cong (locate n m) (index-phase (relative-slot n m (index p)))
  ∙ locate-relative n m (index p) ∙ cong relative (phase-index p)
decode-address n m (capture k) h = cong (locate n m) (index-phase (n + k)) ∙ locate-capture n {m} {k} h

module For {ℓ} (Frame Op Error : Type ℓ) (read : Frame → ℕ → Maybe ℕ) where
  module W = Words.For Frame Op Error read using (at)

  slot : ℕ → List Frame → Maybe Frame
  slot i = W.at (phase i)

  at-ref : List Frame → List Frame → Ref → Maybe Frame
  at-ref live pool (relative p) = W.at p live
  at-ref live pool (capture k) = slot k pool

  drop-head : (i : ℕ) (x : Frame) (xs : List Frame) → slot (suc i) (x ∷ xs) ≡ slot i xs
  drop-head zero _ _ = refl
  drop-head (suc _) _ _ = refl

  private
    empty-slot : (i : ℕ) → slot i [] ≡ nothing
    empty-slot zero = refl
    empty-slot (suc _) = refl

    past-end : (xs : List Frame) (i : ℕ) → slot (length xs + i) xs ≡ nothing
    past-end [] i = empty-slot i
    past-end (x ∷ xs) i = drop-head (length xs + i) x xs ∙ past-end xs i

    captured-slot : (xs ys : List Frame) (i : ℕ) → slot (length xs + i) (xs ++ ys) ≡ slot i ys
    captured-slot [] _ _ = refl
    captured-slot (x ∷ xs) ys i = drop-head (length xs + i) x (xs ++ ys) ∙ captured-slot xs ys i

    live-slot : (xs ys : List Frame) (i : ℕ) →
      slot (relative-slot (length xs) (length ys) i) (xs ++ ys) ≡ slot i xs
    live-slot [] ys i = past-end ys i ∙ sym (empty-slot i)
    live-slot (x ∷ xs) ys zero = refl
    live-slot (x ∷ xs) ys (suc i) =
      drop-head (relative-slot (length xs) (length ys) i) x (xs ++ ys)
      ∙ live-slot xs ys i ∙ sym (drop-head i x xs)

  -- Unconditional in both list lengths, including an empty live history
  -- and an out-of-range capture or relative reference.
  address-lookup : (live pool : List Frame) (r : Ref) →
    W.at (address (length live) (length pool) r) (live ++ pool) ≡ at-ref live pool r
  address-lookup live pool (relative p) =
    live-slot live pool (index p) ∙ cong (λ q → W.at q live) (phase-index p)
  address-lookup live pool (capture k) = captured-slot live pool k

  missing-stays-missing : (live pool : List Frame) (p : Phase) → W.at p live ≡ nothing →
    W.at (address (length live) (length pool) (relative p)) (live ++ pool) ≡ nothing
  missing-stays-missing live pool p missing = address-lookup live pool (relative p) ∙ missing

  -- Packing two lexical closures puts the left pool first. A successful
  -- left capture keeps its slot, and each right capture shifts by that
  -- whole prefix. Dynamic references still resolve against live history.
  private
    in-prefix : (xs ys : List Frame) (i : ℕ) → InRange (length xs) i →
      slot i (xs ++ ys) ≡ slot i xs
    in-prefix [] _ _ ()
    in-prefix (x ∷ xs) ys zero _ = refl
    in-prefix (x ∷ xs) ys (suc i) h = drop-head i x (xs ++ ys)
      ∙ in-prefix xs ys i h ∙ sym (drop-head i x xs)

  pack-left : (live left right : List Frame) (r : Ref) → Valid (length left) r →
    at-ref live (left ++ right) r ≡ at-ref live left r
  pack-left live left right (relative p) _ = refl
  pack-left live left right (capture i) h = in-prefix left right i h

  pack-right : (live left right : List Frame) (r : Ref) →
    at-ref live (left ++ right) (map-ref (length left +_) r) ≡ at-ref live right r
  pack-right live left right (relative p) = refl
  pack-right live left right (capture i) = captured-slot left right i
