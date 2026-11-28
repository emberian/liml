{-# OPTIONS --cubical --safe --guardedness #-}
module OpenImageSyntax where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_)
open import Agda.Builtin.Nat using (_==_)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
open import Cubical.Data.Sigma.Base using (_×_)

-- Opcode 27 exchanges the source and edited instruction tables, the
-- chronological replies retained by the image, and the current cut.
data Op : Type where
  stop : ℕ → ℕ → ℕ → Op
  ask : ℕ → List (ℕ × ℕ) → ℕ → Op
  put : ℕ → ℕ → ℕ → ℕ → Op

Code = List Op
Reply = ℕ × Bool
Event = ℕ × Reply
Tape = List Event

atPC : Code → ℕ → Maybe Op
atPC [] i = nothing
atPC (p ∷ ps) zero = just p
atPC (p ∷ ps) (suc i) = atPC ps i

findKey : ∀ {ℓ} {A : Type ℓ} → ℕ → List (ℕ × A) → Maybe A
findKey k [] = nothing
findKey k ((j , v) ∷ rows) with k == j
... | true = just v
... | false = findKey k rows

dispatch : ℕ → List (ℕ × ℕ) → ℕ → ℕ
dispatch n arms fallback with findKey n arms
... | nothing = fallback
... | just j = j

hasGrant : ℕ → List ℕ → Bool
hasGrant g [] = false
hasGrant g (j ∷ grants) with g == j
... | true = true
... | false = hasGrant g grants

recordEvent : Tape → ℕ → Reply → Tape
recordEvent t q a = t ++ ((q , a) ∷ [])

bit : Bool → ℕ
bit false = 0
bit true = 1

clock : Tape → ℕ
clock [] = 1
clock ((q , n , m) ∷ t) = 2 · clock t + bit m

recent : Tape → ℕ
recent [] = 0
recent ((q , n , m) ∷ []) = n
recent (e ∷ f ∷ t) = recent (f ∷ t)

evaluate : ℕ → ℕ → ℕ → Tape → ℕ
evaluate bias replyGain clockGain t = bias + replyGain · recent t + clockGain · clock t
