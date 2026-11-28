{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeKeyCursorCodec where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Maybe using (Maybe; just; nothing; just-inj)
open import Cubical.Data.Nat.Base using (ℕ; suc)
import GenerativeWire as W
import PureLambdaSyntax as L

-- The first fourteen words are constructors. Larger tokens denote slots.
-- Prefix encoding is self-delimiting and retains annotations and arities.
pattern slot-tag n = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc n)))))))))))))

private
  pushA : L.Ty → List ℕ → List ℕ
  pushA L.key rest = 0 ∷ rest
  pushA L.ticket rest = 1 ∷ rest
  pushA (a L.⇒ b) rest = 2 ∷ pushA a (pushA b rest)
  pushA (a L.⊗ b) rest = 3 ∷ pushA a (pushA b rest)

  mutual
    pushF : W.RawForm → List ℕ → List ℕ
    pushF W.nameW rest = 4 ∷ rest
    pushF (W.replyW k) rest = 5 ∷ pushT k rest
    pushF (W.piW a b) rest = 6 ∷ pushF a (pushF b rest)
    pushF (W.sigmaW a b) rest = 7 ∷ pushF a (pushF b rest)

    pushT : W.RawTerm → List ℕ → List ℕ
    pushT (W.lamW a x) rest = 8 ∷ pushF a (pushT x rest)
    pushT (W.appW a f x) rest = 9 ∷ pushA a (pushT f (pushT x rest))
    pushT (W.pairW b x y) rest = 10 ∷ pushF b (pushT x (pushT y rest))
    pushT (W.firstW b p) rest = 11 ∷ pushA b (pushT p rest)
    pushT (W.secondW a p) rest = 12 ∷ pushA a (pushT p rest)
    pushT (W.asW t a) rest = 13 ∷ pushT t (pushF a rest)
    pushT (W.slotW n) rest = slot-tag n ∷ rest

  data Piece : Type where
    arity : L.Ty → Piece
    form : W.RawForm → Piece
    term : W.RawTerm → Piece

  Stack = List Piece

  -- Reading the stream right to left places every constructor's operands
  -- on the stack in argument order, including a raw form under a binder.
  apply : ℕ → Stack → Maybe Stack
  apply 0 s = just (arity L.key ∷ s)
  apply 1 s = just (arity L.ticket ∷ s)
  apply 2 (arity a ∷ arity b ∷ s) = just (arity (a L.⇒ b) ∷ s)
  apply 3 (arity a ∷ arity b ∷ s) = just (arity (a L.⊗ b) ∷ s)
  apply 4 s = just (form W.nameW ∷ s)
  apply 5 (term k ∷ s) = just (form (W.replyW k) ∷ s)
  apply 6 (form a ∷ form b ∷ s) = just (form (W.piW a b) ∷ s)
  apply 7 (form a ∷ form b ∷ s) = just (form (W.sigmaW a b) ∷ s)
  apply 8 (form a ∷ term x ∷ s) = just (term (W.lamW a x) ∷ s)
  apply 9 (arity a ∷ term f ∷ term x ∷ s) = just (term (W.appW a f x) ∷ s)
  apply 10 (form b ∷ term x ∷ term y ∷ s) = just (term (W.pairW b x y) ∷ s)
  apply 11 (arity b ∷ term p ∷ s) = just (term (W.firstW b p) ∷ s)
  apply 12 (arity a ∷ term p ∷ s) = just (term (W.secondW a p) ∷ s)
  apply 13 (term t ∷ form a ∷ s) = just (term (W.asW t a) ∷ s)
  apply (slot-tag n) s = just (term (W.slotW n) ∷ s)
  apply _ _ = nothing

  step : ℕ → Maybe Stack → Maybe Stack
  step _ nothing = nothing
  step n (just s) = apply n s

  read : List ℕ → Maybe Stack
  read [] = just []
  read (w ∷ ws) = step w (read ws)

  singleton : Maybe Stack → Maybe W.RawTerm
  singleton (just (term x ∷ [])) = just x
  singleton _ = nothing

  -- Each encoder preserves any already decoded suffix, so the round trip
  -- composes through arbitrary nested binder annotations.
  Pushes : (List ℕ → List ℕ) → Piece → Type
  Pushes put x = ∀ {ws s} → read ws ≡ just s → read (put ws) ≡ just (x ∷ s)

  roundA : (a : L.Ty) → Pushes (pushA a) (arity a)
  roundA L.key h = cong (step 0) h
  roundA L.ticket h = cong (step 1) h
  roundA (a L.⇒ b) h = cong (step 2) (roundA a (roundA b h))
  roundA (a L.⊗ b) h = cong (step 3) (roundA a (roundA b h))

  mutual
    roundF : (f : W.RawForm) → Pushes (pushF f) (form f)
    roundF W.nameW h = cong (step 4) h
    roundF (W.replyW k) h = cong (step 5) (roundT k h)
    roundF (W.piW a b) h = cong (step 6) (roundF a (roundF b h))
    roundF (W.sigmaW a b) h = cong (step 7) (roundF a (roundF b h))

    roundT : (t : W.RawTerm) → Pushes (pushT t) (term t)
    roundT (W.lamW a x) h = cong (step 8) (roundF a (roundT x h))
    roundT (W.appW a f x) h = cong (step 9) (roundA a (roundT f (roundT x h)))
    roundT (W.pairW b x y) h = cong (step 10) (roundF b (roundT x (roundT y h)))
    roundT (W.firstW b p) h = cong (step 11) (roundA b (roundT p h))
    roundT (W.secondW a p) h = cong (step 12) (roundA a (roundT p h))
    roundT (W.asW t a) h = cong (step 13) (roundT t (roundF a h))
    roundT (W.slotW n) h = cong (step (slot-tag n)) h

encode : W.RawTerm → List ℕ
encode x = pushT x []

decode : List ℕ → Maybe W.RawTerm
decode ws = singleton (read ws)

round-trip : (x : W.RawTerm) → decode (encode x) ≡ just x
round-trip x = cong singleton (roundT x {ws = []} {s = []} refl)

encode-inj : ∀ {x y} → encode x ≡ encode y → x ≡ y
encode-inj {x} {y} eq = just-inj x y (sym (round-trip x) ∙ cong decode eq ∙ round-trip y)
