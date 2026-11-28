{-# OPTIONS --cubical --safe --guardedness #-}
module ChartProofWire where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using ([]; _∷_; length)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; ≤-trans; ≤-suc; suc-≤-suc; ≤-k+; ≤SumLeft)
open import Cubical.Data.Nat.Properties using (+-comm; +-assoc)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import Cubical.Data.Maybe.Properties using (just-inj; ¬nothing≡just)
open import Cubical.Data.Sigma.Base using (_×_)
import Cubical.Data.Empty.Base as Empty
import ClockProofTransformer as Uniform
import ClockProofWire as U
open import ChartProofTransformer using (Program; linear; set; at; compose)
open import OpenImageWire as W using (Words; Codec)
open import InteractionPacket using (restrict)
open Codec

emit : Program → Words → Words
emit (linear f) w = 0 ∷ put U.framed f w
emit (set z) w = 1 ∷ U.zig z ∷ w
emit (at m f g) w = 2 ∷ m ∷ emit f (emit g w)
emit (compose f g) w = 3 ∷ emit f (emit g w)

private
  data Stack : Type where
    top : Stack
    at-first : ℕ → Stack → Stack
    at-second : ℕ → Program → Stack → Stack
    first : Stack → Stack
    second : Program → Stack → Stack

  data Focus : Type where
    pending : Stack → Focus
    ready : Program → Focus

  plug : Stack → Program → Focus
  plug top f = ready f
  plug (at-first m k) f = pending (at-second m f k)
  plug (at-second m f k) g = plug k (at m f g)
  plug (first k) f = pending (second f k)
  plug (second f k) g = plug k (compose f g)

  bind : ∀ {A B : Type} → Maybe A → (A → Maybe B) → Maybe B
  bind nothing _ = nothing
  bind (just x) f = f x

  bound : ∀ {A B : Type} (m : Maybe A) (f : A → Maybe B) {y} →
    bind m f ≡ just y → Σ[ x ∈ A ] ((m ≡ just x) × (f x ≡ just y))
  bound nothing _ h = Empty.rec (¬nothing≡just h)
  bound (just x) _ h = x , refl , h

  -- The uniform subcodec can consume an entire length-delimited block.
  -- Each chart instruction still spends at least one input word, so the
  -- input length bounds all recursive steps even on hostile framing.
  scan : ℕ → Words → Focus → Maybe (Program × Words)
  scan _ w (ready f) = just (f , w)
  scan zero _ (pending k) = nothing
  scan (suc n) [] (pending k) = nothing
  scan (suc n) (0 ∷ w) (pending k) =
    bind (get U.framed w) (λ x → scan n (snd x) (plug k (linear (fst x))))
  scan (suc n) (1 ∷ []) (pending k) = nothing
  scan (suc n) (1 ∷ z ∷ w) (pending k) = scan n w (plug k (set (U.unzig z)))
  scan (suc n) (2 ∷ []) (pending k) = nothing
  scan (suc n) (2 ∷ m ∷ w) (pending k) = scan n w (pending (at-first m k))
  scan (suc n) (3 ∷ w) (pending k) = scan n w (pending (first k))
  scan (suc n) (suc (suc (suc (suc _))) ∷ w) (pending k) = nothing

  nodes : Program → ℕ
  nodes (linear _) = 1
  nodes (set _) = 1
  nodes (at _ f g) = suc (nodes f + nodes g)
  nodes (compose f g) = suc (nodes f + nodes g)

  reads : (f : Program) (w : Words) (k : Stack) (n : ℕ) →
    scan (nodes f + n) (emit f w) (pending k) ≡ scan n w (plug k f)
  reads (linear f) w k n = cong (λ m → bind m
    (λ x → scan n (snd x) (plug k (linear (fst x))))) (roundtrip U.framed f w)
  reads (set z) w k n = cong (λ t → scan n w (plug k (set t))) (U.unzig-zig z)
  reads (at m f g) w k n =
    cong (λ b → scan b (emit f (emit g w)) (pending (at-first m k))) (sym (+-assoc (nodes f) (nodes g) n))
    ∙ reads f (emit g w) (at-first m k) (nodes g + n) ∙ reads g w (at-second m f k) n
  reads (compose f g) w k n =
    cong (λ b → scan b (emit f (emit g w)) (pending (first k))) (sym (+-assoc (nodes f) (nodes g) n))
    ∙ reads f (emit g w) (first k) (nodes g + n) ∙ reads g w (second f k) n

  enough : ∀ f w → nodes f + length w ≤ length (emit f w)
  enough (linear f) w = suc-≤-suc (≤-suc (block (U.One.save f) w))
    where
    block : ∀ xs w → length w ≤ length (W.Block.emit W.word xs w)
    block [] w = ≤-refl
    block (x ∷ xs) w = ≤-suc (block xs w)
  enough (set z) w = ≤-suc ≤-refl
  enough (at m f g) w = suc-≤-suc (≤-suc
    (subst (_≤ length (emit f (emit g w))) (+-assoc (nodes f) (nodes g) (length w))
      (≤-trans (≤-k+ (enough g w)) (enough f (emit g w)))))
  enough (compose f g) w = suc-≤-suc
    (subst (_≤ length (emit f (emit g w))) (+-assoc (nodes f) (nodes g) (length w))
      (≤-trans (≤-k+ (enough g w)) (enough f (emit g w))))

  start : ∀ f w → scan (length (emit f w)) (emit f w) (pending top) ≡ just (f , w)
  start f w = cong (λ b → scan b (emit f w) (pending top)) (sym p ∙ +-comm n (nodes f))
    ∙ reads f w top n
    where
    limit = ≤-trans (≤SumLeft {n = nodes f} {k = length w}) (enough f w)
    n = fst limit
    p = snd limit

  written : Stack → Words → Words
  written top w = w
  written (at-first m k) w = written k (2 ∷ m ∷ w)
  written (at-second m f k) w = written k (2 ∷ m ∷ emit f w)
  written (first k) w = written k (3 ∷ w)
  written (second f k) w = written k (3 ∷ emit f w)

  tape : Focus → Words → Words
  tape (pending k) = written k
  tape (ready f) = emit f

  put-back : ∀ k f w → tape (plug k f) w ≡ written k (emit f w)
  put-back top f w = refl
  put-back (at-first m k) f w = refl
  put-back (at-second m f k) g w = put-back k (at m f g) w
  put-back (first k) f w = refl
  put-back (second f k) g w = put-back k (compose f g) w

  origin : ∀ n w s {f t} → scan n w s ≡ just (f , t) → emit f t ≡ tape s w
  origin n w (ready f) hit = cong (λ z → emit (fst z) (snd z)) (sym (just-inj _ _ hit))
  origin zero _ (pending k) h = Empty.rec (¬nothing≡just h)
  origin (suc n) [] (pending k) h = Empty.rec (¬nothing≡just h)
  origin (suc n) (0 ∷ w) (pending k) h =
    origin n (snd obj) (plug k (linear (fst obj))) (snd traces)
    ∙ put-back k (linear (fst obj)) (snd obj)
    ∙ cong (λ ws → written k (0 ∷ ws)) (canonical U.framed w (fst traces))
    where
    parsed = bound (get U.framed w) (λ x → scan n (snd x) (plug k (linear (fst x)))) h
    obj = fst parsed
    traces = snd parsed
  origin (suc n) (1 ∷ []) (pending k) h = Empty.rec (¬nothing≡just h)
  origin (suc n) (1 ∷ z ∷ w) (pending k) h =
    origin n w (plug k (set (U.unzig z))) h ∙ put-back k (set (U.unzig z)) w
    ∙ cong (λ m → written k (1 ∷ m ∷ w)) (U.zig-unzig z)
  origin (suc n) (2 ∷ []) (pending k) h = Empty.rec (¬nothing≡just h)
  origin (suc n) (2 ∷ m ∷ w) (pending k) = origin n w (pending (at-first m k))
  origin (suc n) (3 ∷ w) (pending k) = origin n w (pending (first k))
  origin (suc n) (suc (suc (suc (suc _))) ∷ w) (pending k) h = Empty.rec (¬nothing≡just h)

prefix : Codec Program
put prefix = emit
get prefix w = scan (length w) w (pending top)
roundtrip prefix = start
canonical prefix w = origin (length w) w (pending top)

module One = W.Closed prefix

framed : Codec Program
framed = restrict (W.Block.counted W.word) One.save One.load One.load-save One.save-load
