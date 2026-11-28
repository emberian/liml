{-# OPTIONS --cubical --safe --guardedness #-}
module AuthoredResidentWords where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing; map-Maybe)
open import Cubical.Data.Maybe.Properties using (just-inj; ¬nothing≡just)
open import Cubical.Data.Empty.Base using (rec)
import AuthoredResidentSyntax as S

Words = List ℕ
private
  two : ℕ → ℕ
  two n = suc (suc n)

index : ∀ {n} → S.Slot n → ℕ
index S.here = 0
index (S.there v) = suc (index v)

slot : (n i : ℕ) → Maybe (S.Slot n)
slot zero i = nothing
slot (suc n) zero = just S.here
slot (suc n) (suc i) = map-Maybe S.there (slot n i)

slot-index : ∀ {n} (v : S.Slot n) → slot n (index v) ≡ just v
slot-index S.here = refl
slot-index (S.there v) = cong (map-Maybe S.there) (slot-index v)

private
  bit : Bool → ℕ
  bit false = 0
  bit true = 1

  mode : S.Mode → ℕ
  mode S.scalar = 0
  mode S.packet = 1

expr : ∀ {n} → S.Expr n → Words → Words
expr (S.lit b) rest = 0 ∷ bit b ∷ rest
expr (S.ref v) rest = 1 ∷ index v ∷ rest
expr (S.mux c x y) rest = 2 ∷ expr c (expr x (expr y rest))

wire : ∀ {n} → S.Wire n → Words → Words
wire (S.wire d k t) rest = expr d (expr k (expr t rest))

method : ∀ {n} → S.Method n → Words → Words
method (S.askM w m) rest = 0 ∷ wire w (method m rest)
method (S.ifM c x y) rest = 1 ∷ expr c (method x (method y rest))
method (S.deliver a b c) rest = 2 ∷ expr a (expr b (expr c rest))

producer : ∀ {n} → S.Producer n → Words → Words
producer (S.offer q x a m) rest = 0 ∷ mode q ∷ expr x (expr a (method m rest))
producer (S.askP w p) rest = 1 ∷ wire w (producer p rest)
producer (S.ifP c x y) rest = 2 ∷ expr c (producer x (producer y rest))

-- Each stack entry determines its nonterminal and current lexical depth.
-- The scanner descends on unread words, even when a constructor pushes
-- several tasks. The empty stack accepts only at the end of the packet.
private
  data Goal : Type where E M P : ℕ → Goal
  Value : Goal → Type
  Value (E n) = S.Expr n
  Value (M n) = S.Method n
  Value (P n) = S.Producer n

  Stack : List Goal → Type
  Stack [] = Unit
  Stack (g ∷ gs) = Value g × Stack gs

  variable
    n : ℕ
    gs : List Goal
    X : Type

  then? : ∀ {A B : Type} → Maybe A → (A → Maybe B) → Maybe B
  then? nothing k = nothing
  then? (just x) k = k x

  scan : (gs : List Goal) → Words → (Stack gs → Maybe X) → Maybe X
  scan [] [] k = k tt
  scan (E n ∷ gs) (0 ∷ 0 ∷ r) k = scan gs r (λ s → k (S.lit false , s))
  scan (E n ∷ gs) (0 ∷ 1 ∷ r) k = scan gs r (λ s → k (S.lit true , s))
  scan (E n ∷ gs) (1 ∷ i ∷ r) k = then? (slot n i) (λ v → scan gs r (λ s → k (S.ref v , s)))
  scan (E n ∷ gs) (2 ∷ r) k = scan (E n ∷ E n ∷ E n ∷ gs) r
    (λ { (c , x , y , s) → k (S.mux c x y , s) })
  scan (M n ∷ gs) (0 ∷ r) k = scan (E n ∷ E n ∷ E n ∷ M (two n) ∷ gs) r
    (λ { (d , h , t , m , s) → k (S.askM (S.wire d h t) m , s) })
  scan (M n ∷ gs) (1 ∷ r) k = scan (E n ∷ M n ∷ M n ∷ gs) r
    (λ { (c , x , y , s) → k (S.ifM c x y , s) })
  scan (M n ∷ gs) (2 ∷ r) k = scan (E n ∷ E (two n) ∷ E (two n) ∷ gs) r
    (λ { (a , b , c , s) → k (S.deliver a b c , s) })
  scan (P n ∷ gs) (0 ∷ 0 ∷ r) k = scan (E n ∷ E n ∷ M (two n) ∷ gs) r
    (λ { (x , a , m , s) → k (S.offer S.scalar x a m , s) })
  scan (P n ∷ gs) (0 ∷ 1 ∷ r) k = scan (E n ∷ E n ∷ M (two n) ∷ gs) r
    (λ { (x , a , m , s) → k (S.offer S.packet x a m , s) })
  scan (P n ∷ gs) (1 ∷ r) k = scan (E n ∷ E n ∷ E n ∷ P (two n) ∷ gs) r
    (λ { (d , h , t , p , s) → k (S.askP (S.wire d h t) p , s) })
  scan (P n ∷ gs) (2 ∷ r) k = scan (E n ∷ P n ∷ P n ∷ gs) r
    (λ { (c , x , y , s) → k (S.ifP c x y , s) })
  scan _ _ _ = nothing

  expr-prefix : (e : S.Expr n) (gs : List Goal) (r : Words) (k : Stack (E n ∷ gs) → Maybe X) →
    scan (E n ∷ gs) (expr e r) k ≡ scan gs r (λ s → k (e , s))
  expr-prefix (S.lit false) gs r k = refl
  expr-prefix (S.lit true) gs r k = refl
  expr-prefix (S.ref v) gs r k =
    cong (λ o → then? o (λ u → scan gs r (λ s → k (S.ref u , s)))) (slot-index v)
  expr-prefix (S.mux c x y) gs r k = expr-prefix c _ _ _ ∙ expr-prefix x _ _ _ ∙ expr-prefix y gs r _

  method-prefix : (m : S.Method n) (gs : List Goal) (r : Words) (k : Stack (M n ∷ gs) → Maybe X) →
    scan (M n ∷ gs) (method m r) k ≡ scan gs r (λ s → k (m , s))
  method-prefix (S.askM (S.wire d h t) m) gs r k =
    expr-prefix d _ _ _ ∙ expr-prefix h _ _ _ ∙ expr-prefix t _ _ _ ∙ method-prefix m gs r _
  method-prefix (S.ifM c x y) gs r k = expr-prefix c _ _ _ ∙ method-prefix x _ _ _ ∙ method-prefix y gs r _
  method-prefix (S.deliver a b c) gs r k = expr-prefix a _ _ _ ∙ expr-prefix b _ _ _ ∙ expr-prefix c gs r _

  producer-prefix : (p : S.Producer n) (gs : List Goal) (r : Words) (k : Stack (P n ∷ gs) → Maybe X) →
    scan (P n ∷ gs) (producer p r) k ≡ scan gs r (λ s → k (p , s))
  producer-prefix (S.offer S.scalar x a m) gs r k = expr-prefix x _ _ _ ∙ expr-prefix a _ _ _ ∙ method-prefix m gs r _
  producer-prefix (S.offer S.packet x a m) gs r k = expr-prefix x _ _ _ ∙ expr-prefix a _ _ _ ∙ method-prefix m gs r _
  producer-prefix (S.askP (S.wire d h t) p) gs r k =
    expr-prefix d _ _ _ ∙ expr-prefix h _ _ _ ∙ expr-prefix t _ _ _ ∙ producer-prefix p gs r _
  producer-prefix (S.ifP c x y) gs r k = expr-prefix c _ _ _ ∙ producer-prefix x _ _ _ ∙ producer-prefix y gs r _

-- The public entry point parses a complete packet at the supplied lexical
-- depth. Re-encoding at this boundary certifies the successful packet
-- without exposing the scanner's private stack or continuation.
private
  open import Cubical.Data.List.Properties using (discreteList)
  open import Cubical.Data.Nat.Properties using (discreteℕ)
  open import Cubical.Relation.Nullary using (yes; no)

  record Codec (A : Type) : Type where
    field
      prefix : A → Words → Words
      read : Words → Maybe A
      read-emit : ∀ t → read (prefix t []) ≡ just t
      read-trailing : ∀ t w ws → read (prefix t (w ∷ ws)) ≡ nothing

  module Complete {A} (codec : Codec A) where
    open Codec codec

    encode : A → Words
    encode t = prefix t []

    conform : (input : Words) → Maybe A → Maybe (Σ[ t ∈ A ] encode t ≡ input)
    conform _ nothing = nothing
    conform ws (just t) with discreteList discreteℕ (encode t) ws
    ... | no _ = nothing
    ... | yes p = just (t , p)

    check : (ws : Words) → Maybe (Σ[ t ∈ A ] encode t ≡ ws)
    check ws = conform ws (read ws)

    decode : Words → Maybe A
    decode ws = map-Maybe fst (check ws)

    accepts : (ws : Words) (t : A) → decode ws ≡ just t → encode t ≡ ws
    accepts ws t p with check ws
    ... | nothing = rec (¬nothing≡just p)
    ... | just (u , q) = cong encode (sym (just-inj u t p)) ∙ q

    private
      own : (t : A) → map-Maybe fst (conform (encode t) (just t)) ≡ just t
      own t with discreteList discreteℕ (encode t) (encode t)
      ... | no deny = rec (deny refl)
      ... | yes _ = refl

    round : (t : A) → decode (encode t) ≡ just t
    round t = cong (λ o → map-Maybe fst (conform (encode t) o)) (read-emit t) ∙ own t

    rejects-trailing : (t : A) (w : ℕ) (ws : Words) → decode (prefix t (w ∷ ws)) ≡ nothing
    rejects-trailing t w ws = cong (λ o → map-Maybe fst (conform _ o)) (read-trailing t w ws)

    injective : {t u : A} → encode t ≡ encode u → t ≡ u
    injective {t} {u} p = just-inj t u (sym (round t) ∙ cong decode p ∙ round u)

    from-encoding : (ws : Words) (t : A) → encode t ≡ ws → decode ws ≡ just t
    from-encoding ws t h = sym (cong decode h) ∙ round t

  exprCodec : (n : ℕ) → Codec (S.Expr n)
  Codec.prefix (exprCodec n) = expr
  Codec.read (exprCodec n) ws = scan (E n ∷ []) ws (λ s → just (fst s))
  Codec.read-emit (exprCodec n) e = expr-prefix e [] [] _
  Codec.read-trailing (exprCodec n) e w ws = expr-prefix e [] (w ∷ ws) _

  methodCodec : (n : ℕ) → Codec (S.Method n)
  Codec.prefix (methodCodec n) = method
  Codec.read (methodCodec n) ws = scan (M n ∷ []) ws (λ s → just (fst s))
  Codec.read-emit (methodCodec n) m = method-prefix m [] [] _
  Codec.read-trailing (methodCodec n) m w ws = method-prefix m [] (w ∷ ws) _

  producerCodec : (n : ℕ) → Codec (S.Producer n)
  Codec.prefix (producerCodec n) = producer
  Codec.read (producerCodec n) ws = scan (P n ∷ []) ws (λ s → just (fst s))
  Codec.read-emit (producerCodec n) p = producer-prefix p [] [] _
  Codec.read-trailing (producerCodec n) p w ws = producer-prefix p [] (w ∷ ws) _

  wireCodec : (n : ℕ) → Codec (S.Wire n)
  Codec.prefix (wireCodec n) = wire
  Codec.read (wireCodec n) ws = scan (E n ∷ E n ∷ E n ∷ []) ws
    (λ { (d , h , t , _) → just (S.wire d h t) })
  Codec.read-emit (wireCodec n) (S.wire d h t) = expr-prefix d _ _ _ ∙ expr-prefix h _ _ _ ∙ expr-prefix t [] [] _

  Codec.read-trailing (wireCodec n) (S.wire d h t) w ws =
    expr-prefix d _ _ _ ∙ expr-prefix h _ _ _ ∙ expr-prefix t [] (w ∷ ws) _

module Expr (n : ℕ) = Complete (exprCodec n)
module Wire (n : ℕ) = Complete (wireCodec n)
module Method (n : ℕ) = Complete (methodCodec n)
module Producer (n : ℕ) = Complete (producerCodec n)

-- These packets are SAME_SCALAR and OPEN_PROGRAM in
-- tests/test_authored_resident.py, where both execute on the native VM.
module NativePackets where
  open import Cubical.Data.List.Base using (_++_)
  private
    newest : ∀ {n} → S.Expr (suc n)
    newest = S.ref S.here

    previous : ∀ {n} → S.Expr (two n)
    previous = S.ref (S.there S.here)

  same-scalar : S.Producer 0
  same-scalar = S.offer S.scalar (S.lit true) (S.lit false)
    (S.deliver (S.lit true) (S.lit true) newest)

  scalar-words : Words
  scalar-words = 0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 1 ∷ 0 ∷ []

  scalar-encode : Producer.encode 0 same-scalar ≡ scalar-words
  scalar-encode = refl

  scalar-decode : Producer.decode 0 scalar-words ≡ just same-scalar
  scalar-decode = Producer.round 0 same-scalar

  private
    driver : S.Method 5
    driver = S.askM (S.wire previous newest (S.lit true))
      (S.ifM newest
        (S.deliver previous (S.mux newest previous (S.lit false)) newest)
        (S.deliver (S.lit false) previous newest))

    driver-words : Words
    driver-words =
      0 ∷ 1 ∷ 1 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷
      1 ∷ 1 ∷ 0 ∷
      2 ∷ 1 ∷ 1 ∷ 2 ∷ 1 ∷ 0 ∷ 1 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷
      2 ∷ 0 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ 0 ∷ []

  open-program : S.Producer 1
  open-program = S.askP (S.wire newest (S.lit false) newest) (S.ifP newest
    (S.offer S.packet (S.lit false) (S.lit true) driver)
    (S.offer S.scalar (S.lit true) (S.lit false) driver))

  open-words : Words
  open-words = 1 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 2 ∷ 1 ∷ 0 ∷
    0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ (driver-words ++ (0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ driver-words))

  open-encode : Producer.encode 1 open-program ≡ open-words
  open-encode = refl

  open-decode : Producer.decode 1 open-words ≡ just open-program
  open-decode = Producer.round 1 open-program

  missing-capture : Producer.decode 0 open-words ≡ nothing
  missing-capture = refl
