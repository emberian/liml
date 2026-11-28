{-# OPTIONS --cubical --safe --guardedness #-}
module ReplyUniverse where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import Cubical.Data.Sigma.Base using (_×_)
open import Agda.Builtin.Nat using (_==_)

-- The words below are the syntax of rc_term, rc_ty and rp_code used by
-- opcode 32. An address is closed only after it sees the receiving row.
Words = List ℕ
data Term : Type where
  var lit : ℕ → Term
  add bind : Term → Term → Term
  known : ℕ → ℕ → ℕ → Term
  seal : Term → Term → Term → Term

data Ty : Type where
  RNat : Ty
  RGround : Term → Term → Ty

data Program : Type where
  yield : Ty → Term → Program
  read : Ty → Program → Program
  branch : Term → Term → Program → Program → Program

data Addr : Type where
  nat : Addr
  ground : ℕ → ℕ → Addr

Row = ℕ → ℕ

extend : ℕ → Row → Row
extend x ρ zero = x
extend x ρ (suc i) = ρ i

registers : Words → Row
registers [] i = 0
registers (x ∷ vs) = extend x (registers vs)

val : Term → Row → ℕ
val (var i) ρ = ρ i
val (lit n) _ = n
val (add p q) ρ = val p ρ + val q ρ
val (bind p q) ρ = val q (extend (val p ρ) ρ)
val (known r k v) _ = v
val (seal r k p) ρ = val p ρ

eval : Term → Words → ℕ
eval t vs = val t (registers vs)

addr : Ty → Row → Addr
addr RNat _ = nat
addr (RGround r k) ρ = ground (val r ρ) (val k ρ)

address : Ty → Words → Addr
address A vs = addr A (registers vs)

address-words : Addr → Words
address-words nat = 0 ∷ []
address-words (ground r k) = 1 ∷ r ∷ k ∷ []

data Head : Type where
  value : Ty → ℕ → Head
  await : Ty → Program → Head

peek : Program → Words → Head
peek (yield A t) vs = value A (eval t vs)
peek (read A k) vs = await A k
peek (branch a b p q) vs with eval a vs == eval b vs
... | true = peek p vs
... | false = peek q vs

-- Fields on the wire arrive in chronological order, while var 0 always
-- reads the last accepted one. Returning before the prefix ends is a
-- structural rejection, independently of any admission decision.
on-head : ∀ {ℓ} {X : Type ℓ} → X → (Ty → Program → X) → Head → X
on-head abort enter (value _ _) = abort
on-head abort enter (await A k) = enter A k

walk : Program → Words → Words → Maybe (Program × Words)
walk p vs [] = just (p , vs)
walk p vs (v ∷ xs) = on-head nothing (λ _ k → walk k (v ∷ vs) xs) (peek p vs)

push : Words → Words → Words
push vs [] = vs
push vs (v ∷ xs) = push (v ∷ vs) xs

record Fact : Type where
  constructor fact
  field root key candidate : ℕ

-- The source shape and its evidence live separately. Only the selected
-- branch contributes its support to the run.
support : Term → List Fact
support (var _) = []
support (lit _) = []
support (add p q) = support p ++ support q
support (bind p q) = support p ++ support q
support (known r k v) = fact r k v ∷ []
support (seal r k p) = support r ++ support k ++ support p
