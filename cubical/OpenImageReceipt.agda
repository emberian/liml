{-# OPTIONS --cubical --safe --guardedness #-}
module OpenImageReceipt where

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Data.List.Base using ([]; _∷_; length)
open import Cubical.Data.Maybe.Base using (just; nothing)
open import Cubical.Data.Maybe.Properties using (¬nothing≡just)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.Empty.Base as E using (⊥)
import OpenImageMachine as M
import OpenImageReplay as R
import OpenImageSyntax as I
import OpenImageWire as W
open W.Codec

-- The bad result is a single word. All other tags bind a complete
-- retained tape, including the marks of all accepted fresh replies.
private
  empty : W.Codec Unit
  put empty _ t = t
  get empty w = just (tt , w)
  roundtrip empty tt t = refl
  canonical empty w h = cong (λ z → snd z) (sym (just-inj _ _ h))
    where open import Cubical.Data.Maybe.Properties using (just-inj)

  invalid : W.Codec ⊥
  put invalid = E.rec
  get invalid _ = nothing
  roundtrip invalid ()
  canonical invalid w h = E.rec (¬nothing≡just h)

  fields : ℕ → Σ Type W.Codec
  fields 0 = _ , W.pair W.word (W.pair W.word W.tape)
  fields 1 = _ , W.pair W.word (W.pair W.word W.tape)
  fields 2 = Unit , empty
  fields 3 = _ , W.pair W.word W.tape
  fields 4 = _ , W.pair W.word W.tape
  fields 5 = _ , W.pair W.word (W.pair W.word W.tape)
  fields 6 = _ , W.pair W.word W.tape
  fields 7 = _ , W.pair W.word (W.pair W.word (W.pair W.word W.tape))
  fields _ = ⊥ , invalid

Receipt = Σ[ tag ∈ ℕ ] fst (fields tag)

responses : W.Codec Receipt
responses = W.dependent W.word (λ tag → snd (fields tag))

open W.Closed responses public using (save; load; load-save; save-load)

malformed : Receipt
malformed = 2 , tt

packOutcome : I.Tape × M.Outcome → Receipt
packOutcome (_ , M.bad) = malformed
packOutcome (t , M.parked p q) = 5 , p , q , t
packOutcome (t , M.yielded p) = 6 , p , t
packOutcome (t , M.value p v) = 1 , p , v , t
packOutcome (t , M.wrote p g v) = 7 , p , g , v , t
packOutcome (t , M.denied p g) = 0 , p , g , t

data Disposition : Type where
  aligned changed withdrawn : Disposition

reason : ∀ {old new fs i j t} → R.Scan old new fs i j t → Disposition
reason R.end = aligned
reason (R.oldChanged _) = changed
reason (R.newChanged _ _) = changed
reason (R.revoked _ _ _) = withdrawn
reason (R.keep _ _ _ s) = reason s

alignment : ∀ {old new fs i j t} (s : R.Scan old new fs i j t) → R.complete s → reason s ≡ aligned
alignment R.end _ = refl
alignment (R.oldChanged _) ()
alignment (R.newChanged _ _) ()
alignment (R.revoked _ _ _) ()
alignment (R.keep _ _ _ s) h = alignment s h

-- A changed or withdrawn event remains outside retained. Its offset
-- names exactly the next unanswered position of the original tape.
finish : Disposition → I.Tape → Receipt → Receipt
finish aligned _ success = success
finish changed t _ = 3 , length t , t
finish withdrawn t _ = 4 , length t , t

report : ∀ {old new fs i j t} (s : R.Scan old new fs i j t)
       → (ℕ → ℕ → I.Tape → I.Tape × M.Outcome) → Receipt
report s run = finish (reason s) (R.retained s)
               (packOutcome (run (R.oldPC s) (R.newPC s) (R.retained s)))

report-complete : ∀ {old new fs i j t} (s : R.Scan old new fs i j t) (h : R.complete s) run →
  report s run ≡ packOutcome (run (R.oldPC s) (R.newPC s) (R.retained s))
report-complete s h run = cong (λ d → finish d (R.retained s)
                                 (packOutcome (run (R.oldPC s) (R.newPC s) (R.retained s))))
                               (alignment s h)

-- The raw probe also runs the independently expanded higher protocol.
-- The saved question's old continuation lives at PC 1; its new one
-- lives at PC 2 and obtains the second reply before returning at PC 1.
module Relocation where
  original edited : I.Code
  original = I.ask 7 [] 1 ∷ I.stop 99 0 0 ∷ []
  edited = I.ask 7 [] 2 ∷ I.stop 99 0 0 ∷ I.ask 8 [] 1 ∷ []
  prior cut : I.Tape
  prior = (7 , 3 , true) ∷ []
  cut = (7 , 3 , true) ∷ (8 , 4 , false) ∷ []

  packet = W.request 0 1 original edited prior cut []
  input : W.Words
  input = 27 ∷ 0 ∷ 1 ∷ 2 ∷ 1 ∷ 7 ∷ 1 ∷ 0 ∷ 0 ∷ 99 ∷ 0 ∷ 0 ∷
          3 ∷ 1 ∷ 7 ∷ 2 ∷ 0 ∷ 0 ∷ 99 ∷ 0 ∷ 0 ∷ 1 ∷ 8 ∷ 1 ∷ 0 ∷
          1 ∷ 7 ∷ 3 ∷ 1 ∷ 2 ∷ 7 ∷ 3 ∷ 1 ∷ 8 ∷ 4 ∷ 0 ∷ 0 ∷ []
  output : W.Words
  output = 1 ∷ 1 ∷ 99 ∷ 2 ∷ 7 ∷ 3 ∷ 1 ∷ 8 ∷ 4 ∷ 0 ∷ []

  reads : W.load input ≡ just packet
  reads = refl

  module T = M.Table cut []
  module Core = T.Running edited

  scanned = R.validate original edited cut 0 0 prior
  drive-result : save (report scanned (λ _ → Core.drive 1)) ≡ output
  drive-result = refl

  every-expanded-run : (u : T.P.Play (Core.expand 1 (R.newPC scanned) (R.retained scanned))) →
    save (packOutcome (T.E.C.readAt (Core.expand 1 (R.newPC scanned) (R.retained scanned)) u)) ≡ output
  every-expanded-run u = cong (λ v → save (packOutcome v)) (Core.faithful 1 (R.newPC scanned) (R.retained scanned) u) ∙ drive-result
