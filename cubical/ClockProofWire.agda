{-# OPTIONS --cubical --safe --guardedness #-}
module ClockProofWire where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; doubleℕ)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import Cubical.Data.Maybe.Properties using (just-inj; ¬nothing≡just)
open import Cubical.Data.Sigma.Base using (_×_)
import Cubical.Data.Empty.Base as Empty
open import ClockProofTransformer using (Program; incoming; stay; reverse; then)
open import OpenImageWire as W using (Words; Codec)
open Codec
open import InteractionPacket using (restrict)

emit : Program → Words → Words
emit incoming w = 0 ∷ w
emit stay w = 1 ∷ w
emit (reverse f) w = 2 ∷ emit f w
emit (then f g) w = 3 ∷ emit f (emit g w)

private
  -- A stack records which part of a prefix expression is still owed.
  data Stack : Type where
    top : Stack
    inverse first : Stack → Stack
    second : Program → Stack → Stack

  data Focus : Type where
    pending : Stack → Focus
    ready : Program → Focus

  plug : Stack → Program → Focus
  plug top f = ready f
  plug (inverse k) f = plug k (reverse f)
  plug (first k) f = pending (second f k)
  plug (second f k) g = plug k (then f g)

  scan : Words → Focus → Maybe (Program × Words)
  scan w (ready f) = just (f , w)
  scan [] (pending k) = nothing
  scan (0 ∷ w) (pending k) = scan w (plug k incoming)
  scan (1 ∷ w) (pending k) = scan w (plug k stay)
  scan (2 ∷ w) (pending k) = scan w (pending (inverse k))
  scan (3 ∷ w) (pending k) = scan w (pending (first k))
  scan (suc (suc (suc (suc _))) ∷ w) (pending k) = nothing

  reads : ∀ f w k → scan (emit f w) (pending k) ≡ scan w (plug k f)
  reads incoming w k = refl
  reads stay w k = refl
  reads (reverse f) w k = reads f w (inverse k)
  reads (then f g) w k = reads f (emit g w) (first k) ∙ reads g w (second f k)

  written : Stack → Words → Words
  written top w = w
  written (inverse k) w = written k (2 ∷ w)
  written (first k) w = written k (3 ∷ w)
  written (second f k) w = written k (3 ∷ emit f w)

  tape : Focus → Words → Words
  tape (pending k) = written k
  tape (ready f) = emit f

  put-back : ∀ k f w → tape (plug k f) w ≡ written k (emit f w)
  put-back top f w = refl
  put-back (inverse k) f w = put-back k (reverse f) w
  put-back (first k) f w = refl
  put-back (second f k) g w = put-back k (then f g) w

  origin : ∀ w s {f t} → scan w s ≡ just (f , t) → emit f t ≡ tape s w
  origin w (ready f) hit = cong (λ z → emit (fst z) (snd z)) (sym (just-inj _ _ hit))
  origin [] (pending k) bad = Empty.rec (¬nothing≡just bad)
  origin (0 ∷ w) (pending k) h = origin w (plug k incoming) h ∙ put-back k incoming w
  origin (1 ∷ w) (pending k) h = origin w (plug k stay) h ∙ put-back k stay w
  origin (2 ∷ w) (pending k) h = origin w (pending (inverse k)) h
  origin (3 ∷ w) (pending k) h = origin w (pending (first k)) h
  origin (suc (suc (suc (suc _))) ∷ w) (pending k) bad = Empty.rec (¬nothing≡just bad)

-- Both laws hold with an arbitrary following word stream. The outer
-- length counts words and its payload must be exactly one whole program.
prefix : Codec Program
put prefix = emit
get prefix w = scan w (pending top)
roundtrip prefix f w = reads f w top
canonical prefix w = origin w (pending top)

module One = W.Closed prefix

framed : Codec Program
framed = restrict (W.Block.counted W.word) One.save One.load One.load-save One.save-load

zig : ℤ → ℕ
zig (pos n) = doubleℕ n
zig (negsuc n) = suc (doubleℕ n)

private
  advance : ℤ → ℤ
  advance (pos n) = pos (suc n)
  advance (negsuc n) = negsuc (suc n)

unzig : ℕ → ℤ
unzig 0 = pos 0
unzig 1 = negsuc 0
unzig (suc (suc n)) = advance (unzig n)

unzig-zig : (z : ℤ) → unzig (zig z) ≡ z
unzig-zig (pos zero) = refl
unzig-zig (pos (suc n)) = cong advance (unzig-zig (pos n))
unzig-zig (negsuc zero) = refl
unzig-zig (negsuc (suc n)) = cong advance (unzig-zig (negsuc n))

zig-unzig : (n : ℕ) → zig (unzig n) ≡ n
zig-unzig 0 = refl
zig-unzig 1 = refl
zig-unzig (suc (suc n)) = twice (unzig n) ∙ cong (λ k → suc (suc k)) (zig-unzig n)
  where
  twice : ∀ z → zig (advance z) ≡ suc (suc (zig z))
  twice (pos _) = refl
  twice (negsuc _) = refl

signed : Codec ℤ
signed = restrict W.word zig (λ n → just (unzig n)) (λ z → cong just (unzig-zig z))
  (λ n hit → cong zig (sym (just-inj _ _ hit)) ∙ zig-unzig n)
