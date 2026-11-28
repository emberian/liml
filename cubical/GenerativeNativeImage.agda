{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeNativeImage where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.List.Base using (List; []; _∷_; rev; length; _++_; map)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Relation.Nullary using (yes; no)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeRequestSource as S
import GenerativeGroundSelectors as Q
import GenerativeGroundOwnership as O
import GenerativeGroundStore as Store
import GenerativeWireImage as W
import GenerativeWirePacket as R
import GenerativeHandoffScript as Pair

bit : Bool → ℕ
bit false = 0
bit true = 1

-- A standalone image contains four normalized operands, the unabridged
-- external clock and every lexical value with its checked declaration.
-- A fresh grant dictionary and the independently delivered reply come later.
packet : ∀ {Γ} {T : G.Tel Γ} (g : Q.Ground Γ) → G.Valid T → S.Request T →
  Store.D.Env Γ → Bool → List Bool → List ℕ
packet {T = T} g valid req ρ home route =
  Q.words (Q.lower g req) ++
  (bit home ∷ length route ∷ (map bit route ++ (Store.width shape ∷ Store.rows shape ρ)))
  where shape = O.lower-layout g T

record World (Γ : L.Ctx) : Type where
  constructor world
  field env : Store.D.Env Γ

-- User values are in declaration order. Construct the valuation on the
-- reversed input to consume the newest de Bruijn binding first.
read-world : ∀ {Γ} → Q.Ground Γ → List ℕ → Maybe (World Γ)
read-world Q.emptyG [] = just (world (λ ()))
read-world Q.emptyG (_ ∷ _) = nothing
read-world (Q.keyG g) [] = nothing
read-world (Q.keyG g) (x ∷ xs) with read-world g xs
... | nothing = nothing
... | just (world ρ) = just (world (Store.D.extend ρ x))
read-world (Q.ticketG g) [] = nothing
read-world (Q.ticketG g) (x ∷ xs) with read-world g xs
... | nothing = nothing
... | just (world ρ) = just (world (Store.D.extend ρ x))

opened : (im : W.Image) → Q.Ground (W.Image.spine im) → (o : W.Origin im) →
  Store.D.Env (W.Image.spine im) → Bool → List Bool → List ℕ
opened im g o = packet g Src.valid (R.At.Opening.request Src.opening)
  where module Src = W.Origin o

-- This is the raw frontend entry point. Every nonempty image passes through
-- the formation and four operand judgments in open-image. Source declaration
-- order is newest-first on the input wire, oldest-first in the native rows.
open-words : (im : W.Image) → Q.Ground (W.Image.spine im) →
  List ℕ → Bool → List Bool → List ℕ
open-words im g values home route with W.open-image im | read-world g (rev values)
... | yes o | just (world ρ) = opened im g o ρ home route
... | _ | _ = []

projection-image : ℕ → ℕ → Bool → List Bool → List ℕ
projection-image key witness = packet (Q.ticketG (Q.keyG Q.emptyG)) Pair.valid Pair.script
  (Store.D.extend (Store.D.extend (λ ()) key) witness)

projection-words : (key witness : ℕ) (home : Bool) (route : List Bool) →
  projection-image key witness home route ≡
  1 ∷ 0 ∷ 2 ∷ 0 ∷ bit home ∷ length route ∷ (map bit route ++ (2 ∷ 0 ∷ 0 ∷ key ∷ 1 ∷ 0 ∷ witness ∷ []))
projection-words key witness home route = refl

example : List ℕ
example = projection-image 10 4 false (true ∷ [])

example-words : example ≡ 1 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 1 ∷ 1 ∷ 2 ∷ 0 ∷ 0 ∷ 10 ∷ 1 ∷ 0 ∷ 4 ∷ []
example-words = refl
