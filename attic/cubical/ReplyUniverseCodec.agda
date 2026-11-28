{-# OPTIONS --cubical --safe --guardedness #-}
module ReplyUniverseCodec where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing; map-Maybe)
open import Cubical.Data.Maybe.Properties using (just-inj; ¬nothing≡just)
open import Cubical.Data.Empty as Empty using ()
open import Cubical.Data.Sigma.Base using (_×_)
open import ReplyUniverse
import OpenImageWire as W

Rows = List Words

term : Term → Words → Words
term (var i) s = 0 ∷ i ∷ s
term (lit n) s = 1 ∷ n ∷ s
term (add a b) s = term a (term b (2 ∷ s))
term (bind a b) s = term a (term b (3 ∷ s))
term (known r k v) s = 4 ∷ r ∷ k ∷ v ∷ s
term (seal r k p) s = term r (term k (term p (5 ∷ s)))

type : Ty → Words → Words
type RNat s = 6 ∷ s
type (RGround r k) s = term r (term k (7 ∷ s))

rows : Program → Rows → Rows
rows (yield A t) s = (0 ∷ type A (term t [])) ∷ s
rows (read A k) s = rows k ((1 ∷ type A []) ∷ s)
rows (branch a b p q) s = rows p (rows q ((2 ∷ term a (term b [])) ∷ s))

private
  data Checked {A X : Type} (write : A → X) (input : X) : Type where
    bad : Checked write input
    ok : (a : A) → write a ≡ input → Checked write input

  forget : ∀ {A X write input} → Checked {A} {X} write input → Maybe A
  forget bad = nothing
  forget (ok a _) = just a

  data Item : Type where T : Term → Item ; A : Ty → Item

  tape : List Item → Words → Words
  tape [] s = s
  tape (T t ∷ st) s = tape st (term t s)
  tape (A a ∷ st) s = tape st (type a s)

  unpack : (w : Words) (st : List Item) → Checked (λ stk → tape stk []) (tape st w)
  unpack [] st = ok st refl
  unpack (0 ∷ i ∷ w) st = unpack w (T (var i) ∷ st)
  unpack (1 ∷ n ∷ w) st = unpack w (T (lit n) ∷ st)
  unpack (2 ∷ w) (T b ∷ T a ∷ st) = unpack w (T (add a b) ∷ st)
  unpack (3 ∷ w) (T b ∷ T a ∷ st) = unpack w (T (bind a b) ∷ st)
  unpack (4 ∷ r ∷ k ∷ v ∷ w) st = unpack w (T (known r k v) ∷ st)
  unpack (5 ∷ w) (T p ∷ T k ∷ T r ∷ st) = unpack w (T (seal r k p) ∷ st)
  unpack (6 ∷ w) st = unpack w (A RNat ∷ st)
  unpack (7 ∷ w) (T k ∷ T r ∷ st) = unpack w (A (RGround r k) ∷ st)
  unpack _ _ = bad

  -- Quantify over the *result* of the stack parser. Putting a term
  -- in front of any remaining tape has exactly the effect of one push.
  term-push : ∀ t w st → unpack (term t w) st ≡ unpack w (T t ∷ st)
  term-push (var _) _ _ = refl
  term-push (lit _) _ _ = refl
  term-push (add a b) w st = term-push a _ st ∙ term-push b _ (T a ∷ st)
  term-push (bind a b) w st = term-push a _ st ∙ term-push b _ (T a ∷ st)
  term-push (known _ _ _) _ _ = refl
  term-push (seal r k p) w st = term-push r _ st ∙ term-push k _ (T r ∷ st)
    ∙ term-push p _ (T k ∷ T r ∷ st)

  type-push : ∀ a w st → unpack (type a w) st ≡ unpack w (A a ∷ st)
  type-push RNat _ _ = refl
  type-push (RGround r k) w st = term-push r _ st ∙ term-push k _ (T r ∷ st)

  stack : List Program → Rows → Rows
  stack [] s = s
  stack (p ∷ ps) s = stack ps (rows p s)

  record Step (row : Words) (st : List Program) : Type where
    constructor step
    field
      next : List Program
      conserve : (tail : Rows) → stack next tail ≡ stack st (row ∷ tail)

  CheckedTape : Words → Type
  CheckedTape = λ w → Checked (λ stk → tape stk []) w
  ret-step : ∀ w st → CheckedTape w → Maybe (Step (0 ∷ w) st)
  ret-step w st (ok (T t ∷ A a ∷ []) e) =
    just (step (yield a t ∷ st) (λ s → cong (λ z → stack st ((0 ∷ z) ∷ s)) e))
  ret-step _ _ _ = nothing

  read-step : ∀ w p st → CheckedTape w → Maybe (Step (1 ∷ w) (p ∷ st))
  read-step w p st (ok (A a ∷ []) e) =
    just (step (read a p ∷ st) (λ s → cong (λ z → stack (p ∷ st) ((1 ∷ z) ∷ s)) e))
  read-step _ _ _ _ = nothing

  branch-step : ∀ w q p st → CheckedTape w → Maybe (Step (2 ∷ w) (q ∷ p ∷ st))
  branch-step w q p st (ok (T b ∷ T a ∷ []) e) =
    just (step (branch a b p q ∷ st) (λ s → cong (λ z → stack (q ∷ p ∷ st) ((2 ∷ z) ∷ s)) e))
  branch-step _ _ _ _ _ = nothing

  assemble : (row : Words) (st : List Program) → Maybe (Step row st)
  assemble (0 ∷ w) st = ret-step w st (unpack w [])
  assemble (1 ∷ w) (p ∷ st) = read-step w p st (unpack w [])
  assemble (2 ∷ w) (q ∷ p ∷ st) = branch-step w q p st (unpack w [])
  assemble _ _ = nothing

  decode : (rs : Rows) (st : List Program) → Checked (λ stk → stack stk []) (stack st rs)
  decode [] st = ok st refl
  decode (row ∷ rs) st with assemble row st
  ... | nothing = bad
  ... | just (step next h) with decode rs next
  ...   | bad = bad
  ...   | ok out eq = ok out (eq ∙ h rs)

  finish : (rs : Rows) (st : List Program) → Maybe (List Program)
  finish rs st = forget (decode rs st)

  -- Row proofs are erased before comparing the executable parsers. A
  -- source proof can vary even when the read stack is already determined.
  continue : (rs : Rows) → Maybe (List Program) → Maybe (List Program)
  continue rs nothing = nothing
  continue rs (just st) = finish rs st

  arity : ∀ row st → Maybe (List Program)
  arity row st = map-Maybe Step.next (assemble row st)

  one : ∀ row rs st → finish (row ∷ rs) st ≡ continue rs (arity row st)
  one row rs st with assemble row st
  ... | nothing = refl
  ... | just h with decode rs (Step.next h)
  ...   | bad = refl
  ...   | ok _ _ = refl

  ret-row : ∀ a t st → arity (0 ∷ type a (term t [])) st ≡ just (yield a t ∷ st)
  ret-row a t st = cong (λ c → map-Maybe Step.next (ret-step (type a (term t [])) st c))
    (type-push a (term t []) [] ∙ term-push t [] (A a ∷ []))

  read-row : ∀ a p st → arity (1 ∷ type a []) (p ∷ st) ≡ just (read a p ∷ st)
  read-row a p st = cong (λ c → map-Maybe Step.next (read-step (type a []) p st c)) (type-push a [] [])

  branch-row : ∀ a b p q st → arity (2 ∷ term a (term b [])) (q ∷ p ∷ st) ≡ just (branch a b p q ∷ st)
  branch-row a b p q st = cong (λ c → map-Maybe Step.next (branch-step (term a (term b [])) q p st c))
    (term-push a (term b []) [] ∙ term-push b [] (T a ∷ []))

  push-program : ∀ p rs st → finish (rows p rs) st ≡ finish rs (p ∷ st)
  push-program (yield a t) rs st = one (0 ∷ type a (term t [])) rs st ∙ cong (continue rs) (ret-row a t st)
  push-program (read a p) rs st = push-program p _ st ∙ one (1 ∷ type a []) rs (p ∷ st) ∙ cong (continue rs) (read-row a p st)
  push-program (branch a b p q) rs st = push-program p _ st ∙ push-program q _ (p ∷ st)
    ∙ one (2 ∷ term a (term b [])) rs (q ∷ p ∷ st) ∙ cong (continue rs) (branch-row a b p q st)

  rowCodec = W.Block.counted (W.Block.counted W.word)
  sole : Maybe (List Program) → Maybe Program
  sole (just (p ∷ [])) = just p
  sole _ = nothing

  singleton : ∀ {rs} → Checked (λ ps → stack ps []) rs → Checked (λ p → rows p []) rs
  singleton (ok (p ∷ []) e) = ok p e
  singleton _ = bad

  erase-singleton : ∀ {rs} (x : Checked (λ ps → stack ps []) rs) → forget (singleton x) ≡ sole (forget x)
  erase-singleton bad = refl
  erase-singleton (ok [] _) = refl
  erase-singleton (ok (_ ∷ []) _) = refl
  erase-singleton (ok (_ ∷ _ ∷ _) _) = refl

  parseRows : (rs : Rows) → Checked (λ p → rows p []) rs
  parseRows rs = singleton (decode rs [])

  roundRows : ∀ p → forget (parseRows (rows p [])) ≡ just p
  roundRows p = erase-singleton (decode (rows p []) []) ∙ cong sole (push-program p [] [])

  picked : Maybe (Rows × Words) → Maybe (Program × Words)
  picked nothing = nothing
  picked (just (rs , t)) = map-Maybe (_, t) (forget (parseRows rs))

  origin : ∀ u {p t} → picked u ≡ just (p , t) →
    Σ[ rs ∈ Rows ] ((u ≡ just (rs , t)) × (rows p [] ≡ rs))
  origin nothing h = Empty.rec (¬nothing≡just h)
  origin (just (rs , t)) h with parseRows rs
  ... | bad = Empty.rec (¬nothing≡just h)
  ... | ok q e = rs , cong (λ z → just (rs , snd z)) same , sym (cong (λ z → rows (fst z) []) same) ∙ e
    where same = just-inj _ _ h

protocol : W.Codec Program
W.Codec.put protocol p = W.Codec.put rowCodec (rows p [])
W.Codec.get protocol w = picked (W.Codec.get rowCodec w)
W.Codec.roundtrip protocol p t = cong picked (W.Codec.roundtrip rowCodec (rows p []) t)
  ∙ cong (map-Maybe (_, t)) (roundRows p)
W.Codec.canonical protocol w {a = p} {tail = t} h =
  cong (λ rs → W.Codec.put rowCodec rs t) eq ∙ W.Codec.canonical rowCodec w consumed
  where
  matched = origin (W.Codec.get rowCodec w) h
  consumed = fst (snd matched)
  eq = snd (snd matched)

encode : Program → Words → Words
encode = W.Codec.put protocol
parse : Words → Maybe (Program × Words)
parse = W.Codec.get protocol

injective : ∀ {p q xs ys} → encode p xs ≡ encode q ys → (p , xs) ≡ (q , ys)
injective {p} {q} {xs} {ys} h = just-inj _ _
  (sym (W.Codec.roundtrip protocol p xs) ∙ cong parse h ∙ W.Codec.roundtrip protocol q ys)
