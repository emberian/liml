{-# OPTIONS --cubical --safe --guardedness #-}
module OpenImageWire where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (List; []; _∷_; length)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing; map-Maybe)
open import Cubical.Data.Maybe.Properties using (just-inj; ¬nothing≡just)
open import Cubical.Data.Sigma.Base using (_×_)
import Cubical.Data.Empty.Base as Empty

Words = List ℕ

-- Every codec reads one object from the front of a stream. Both laws
-- quantify over the suffix, allowing instruction blocks to be composed.
record Codec (A : Type) : Type where
  field
    put : A → Words → Words
    get : Words → Maybe (A × Words)
    roundtrip : (a : A) (tail : Words) → get (put a tail) ≡ just (a , tail)
    canonical : (w : Words) {a : A} {tail : Words}
              → get w ≡ just (a , tail) → put a tail ≡ w
open Codec

private
  bind : ∀ {A B : Type} → Maybe A → (A → Maybe B) → Maybe B
  bind nothing f = nothing
  bind (just a) f = f a

  bind-origin : ∀ {A B : Type} (m : Maybe A) (f : A → Maybe B) {b}
              → bind m f ≡ just b → Σ[ a ∈ A ] ((m ≡ just a) × (f a ≡ just b))
  bind-origin nothing f h = Empty.rec (¬nothing≡just h)
  bind-origin (just a) f h = a , refl , h

  map-origin : ∀ {A B : Type} (f : A → B) (m : Maybe A) {b}
             → map-Maybe f m ≡ just b → Σ[ a ∈ A ] ((m ≡ just a) × (f a ≡ b))
  map-origin f nothing h = Empty.rec (¬nothing≡just h)
  map-origin f (just a) h = a , refl , just-inj _ _ h

  map-pair : ∀ {A B : Type} → (A → B) → A × Words → B × Words
  map-pair f (a , t) = f a , t

word : Codec ℕ
put word = _∷_
get word [] = nothing
get word (n ∷ w) = just (n , w)
roundtrip word a t = refl
canonical word [] h = Empty.rec (¬nothing≡just h)
canonical word (n ∷ w) h = cong (λ p → fst p ∷ snd p) (sym (just-inj _ _ h))

dependent : ∀ {A} {B : A → Type} → Codec A → ((a : A) → Codec (B a)) → Codec (Σ A B)
put (dependent p q) (a , b) t = put p a (put (q a) b t)
get (dependent p q) w = bind (get p w) (λ z → map-Maybe (map-pair (fst z ,_)) (get (q (fst z)) (snd z)))
roundtrip (dependent p q) (a , b) t =
  cong (λ m → bind m (λ z → map-Maybe (map-pair (fst z ,_)) (get (q (fst z)) (snd z))))
       (roundtrip p a (put (q a) b t))
  ∙ cong (map-Maybe (map-pair (a ,_))) (roundtrip (q a) b t)
canonical (dependent p q) w {a = ab} {t} h =
  cong (λ z → put p (fst (fst z)) (put (q (fst (fst z))) (snd (fst z)) (snd z))) (sym out-path)
  ∙ cong (put p (fst first)) (canonical (q (fst first)) (snd first) second-path)
  ∙ canonical p w first-path
  where
  first-result = bind-origin (get p w) (λ z → map-Maybe (map-pair (fst z ,_)) (get (q (fst z)) (snd z))) h
  first = fst first-result
  first-path = fst (snd first-result)
  second-result = map-origin (map-pair (fst first ,_)) (get (q (fst first)) (snd first)) (snd (snd first-result))
  second-path = fst (snd second-result)
  out-path = snd (snd second-result)

pair : ∀ {A B} → Codec A → Codec B → Codec (A × B)
pair p q = dependent p (λ _ → q)

module Block {A : Type} (p : Codec A) where
  emit : List A → Words → Words
  emit [] t = t
  emit (x ∷ xs) t = put p x (emit xs t)

  read : ℕ → Words → Maybe (List A × Words)
  read zero w = just ([] , w)
  read (suc n) w = bind (get p w) (λ z → map-Maybe (map-pair (fst z ∷_)) (read n (snd z)))

  read-emit : (xs : List A) (t : Words) → read (length xs) (emit xs t) ≡ just (xs , t)
  read-emit [] t = refl
  read-emit (x ∷ xs) t =
    cong (λ m → bind m (λ z → map-Maybe (map-pair (fst z ∷_)) (read (length xs) (snd z))))
         (roundtrip p x (emit xs t))
    ∙ cong (map-Maybe (map-pair (x ∷_))) (read-emit xs t)

  emit-read : (n : ℕ) (w : Words) {xs : List A} {t : Words}
            → read n w ≡ just (xs , t) → (length xs ≡ n) × (emit xs t ≡ w)
  emit-read zero w h = subst (λ z → (length (fst z) ≡ zero) × (emit (fst z) (snd z) ≡ w))
                             (just-inj _ _ h) (refl , refl)
  emit-read (suc n) w h =
    subst (λ z → (length (fst z) ≡ suc n) × (emit (fst z) (snd z) ≡ w)) out-path
          (cong suc (fst rec) , (cong (put p (fst item)) (snd rec) ∙ canonical p w item-path))
    where
    first-result = bind-origin (get p w) (λ z → map-Maybe (map-pair (fst z ∷_)) (read n (snd z))) h
    item = fst first-result
    item-path = fst (snd first-result)
    second-result = map-origin (map-pair (fst item ∷_)) (read n (snd item)) (snd (snd first-result))
    more-path = fst (snd second-result)
    out-path = snd (snd second-result)
    rec = emit-read n (snd item) more-path

  counted : Codec (List A)
  put counted xs t = length xs ∷ emit xs t
  get counted [] = nothing
  get counted (n ∷ w) = read n w
  roundtrip counted = read-emit
  canonical counted [] h = Empty.rec (¬nothing≡just h)
  canonical counted (n ∷ w) h = cong₂ _∷_ (fst exact) (snd exact)
    where exact = emit-read n w h

import OpenImageSyntax as I
open import Cubical.Data.Bool.Base using (Bool; false; true)

private
  triple = pair word (pair word word)
  arms = Block.counted (pair word word)
  asking = pair word (pair word arms)
  writing = pair word triple
  endOp : ℕ × (ℕ × ℕ) → I.Op
  endOp (b , l , c) = I.stop b l c
  askOp : ℕ × (ℕ × List (ℕ × ℕ)) → I.Op
  askOp (key , def , rows) = I.ask key rows def
  putOp : ℕ × (ℕ × (ℕ × ℕ)) → I.Op
  putOp (grant , b , l , c) = I.put grant b l c

  emitOp : I.Op → Words → Words
  emitOp (I.stop b l c) t = 0 ∷ put triple (b , l , c) t
  emitOp (I.ask key rows def) t = 1 ∷ put asking (key , def , rows) t
  emitOp (I.put g b l c) t = 2 ∷ put writing (g , b , l , c) t

  tag-sound : ∀ {A} (p : Codec A) (make : A → I.Op) (tag : ℕ)
    (form : (a : A) (t : Words) → emitOp (make a) t ≡ tag ∷ put p a t)
    (w : Words) {op tail}
    → map-Maybe (map-pair make) (get p w) ≡ just (op , tail) → emitOp op tail ≡ tag ∷ w
  tag-sound p make tag form w eq =
    cong (λ z → emitOp (fst z) (snd z)) (sym (snd (snd hit)))
    ∙ form (fst obj) (snd obj) ∙ cong (tag ∷_) (canonical p w (fst (snd hit)))
    where
    hit = map-origin (map-pair make) (get p w) eq
    obj = fst hit

instruction : Codec I.Op
put instruction = emitOp
get instruction [] = nothing
get instruction (0 ∷ w) = map-Maybe (map-pair endOp) (get triple w)
get instruction (1 ∷ w) = map-Maybe (map-pair askOp) (get asking w)
get instruction (2 ∷ w) = map-Maybe (map-pair putOp) (get writing w)
get instruction (suc (suc (suc n)) ∷ w) = nothing
roundtrip instruction (I.stop b l c) t = cong (map-Maybe (map-pair endOp)) (roundtrip triple (b , l , c) t)
roundtrip instruction (I.ask k rs d) t = cong (map-Maybe (map-pair askOp)) (roundtrip asking (k , d , rs) t)
roundtrip instruction (I.put g b l c) t = cong (map-Maybe (map-pair putOp)) (roundtrip writing (g , b , l , c) t)
canonical instruction [] h = Empty.rec (¬nothing≡just h)
canonical instruction (0 ∷ w) h = tag-sound triple endOp 0 (λ _ _ → refl) w h
canonical instruction (1 ∷ w) h = tag-sound asking askOp 1 (λ _ _ → refl) w h
canonical instruction (2 ∷ w) h = tag-sound writing putOp 2 (λ _ _ → refl) w h
canonical instruction (suc (suc (suc n)) ∷ w) h = Empty.rec (¬nothing≡just h)

program : Codec I.Code
program = Block.counted instruction

mark : Codec Bool
put mark b t = I.bit b ∷ t
get mark [] = nothing
get mark (0 ∷ w) = just (false , w)
get mark (1 ∷ w) = just (true , w)
get mark (suc (suc n) ∷ w) = nothing
roundtrip mark false t = refl
roundtrip mark true t = refl
canonical mark [] h = Empty.rec (¬nothing≡just h)
canonical mark (0 ∷ w) h = cong (λ z → I.bit (fst z) ∷ snd z) (sym (just-inj _ _ h))
canonical mark (1 ∷ w) h = cong (λ z → I.bit (fst z) ∷ snd z) (sym (just-inj _ _ h))
canonical mark (suc (suc n) ∷ w) h = Empty.rec (¬nothing≡just h)

tape : Codec I.Tape
tape = Block.counted (pair word (pair word mark))

record Packet : Type where
  constructor request
  field
    entry fuel : ℕ
    original edited : I.Code
    recorded facts : I.Tape
    grants : List ℕ
open Packet public

private
  Fields = ℕ × (ℕ × (I.Code × (I.Code × (I.Tape × (I.Tape × List ℕ)))))
  body : Codec Fields
  body = pair word (pair word (pair program (pair program (pair tape (pair tape (Block.counted word))))))
  fields : Packet → Fields
  fields p = entry p , fuel p , original p , edited p , recorded p , facts p , grants p
  build : Fields → Packet
  build (i , n , p , q , t , f , gs) = request i n p q t f gs

  expect : (tag : ℕ) (w : Words) → Maybe Words
  expect zero (zero ∷ w) = just w
  expect (suc k) (suc n ∷ w) = expect k (n ∷ w)
  expect _ _ = nothing

  expect-put : (k : ℕ) (w : Words) → expect k (k ∷ w) ≡ just w
  expect-put zero w = refl
  expect-put (suc k) w = expect-put k w

  expect-sound : (k : ℕ) (w : Words) {t : Words} → expect k w ≡ just t → k ∷ t ≡ w
  expect-sound zero [] h = Empty.rec (¬nothing≡just h)
  expect-sound (suc k) [] h = Empty.rec (¬nothing≡just h)
  expect-sound zero (zero ∷ w) h = cong (zero ∷_) (sym (just-inj _ _ h))
  expect-sound zero (suc n ∷ w) h = Empty.rec (¬nothing≡just h)
  expect-sound (suc k) (zero ∷ w) h = Empty.rec (¬nothing≡just h)
  expect-sound (suc k) (suc n ∷ w) h = cong inc (expect-sound k (n ∷ w) h)
    where
    inc : Words → Words
    inc [] = []
    inc (n ∷ w) = suc n ∷ w

-- The same field order, count units, and strict Boolean fields as opcode 27.
packet : Codec Packet
put packet p t = 27 ∷ put body (fields p) t
get packet w = bind (expect 27 w) λ raw → map-Maybe (map-pair build) (get body raw)
roundtrip packet p t =
  cong (λ m → bind m (λ raw → map-Maybe (map-pair build) (get body raw)))
       (expect-put 27 (put body (fields p) t))
  ∙ cong (map-Maybe (map-pair build)) (roundtrip body (fields p) t)
canonical packet w h =
  cong (λ z → put packet (fst z) (snd z)) (sym out-path)
  ∙ cong (27 ∷_) (canonical body raw body-path)
  ∙ expect-sound 27 w tag-path
  where
  tag-result = bind-origin (expect 27 w) (λ raw → map-Maybe (map-pair build) (get body raw)) h
  raw = fst tag-result
  tag-path = fst (snd tag-result)
  payload = map-origin (map-pair build) (get body raw) (snd (snd tag-result))
  body-path = fst (snd payload)
  out-path = snd (snd payload)

private
  at-end : ∀ {A : Type} → A × Words → Maybe A
  at-end (a , []) = just a
  at-end (a , _ ∷ _) = nothing

module Closed {A : Type} (c : Codec A) where
  load : Words → Maybe A
  load w = bind (get c w) at-end

  save : A → Words
  save p = put c p []

  load-save : (p : A) → load (save p) ≡ just p
  load-save p = cong (λ z → bind z at-end) (roundtrip c p [])

  save-load : (w : Words) {p : A} → load w ≡ just p → save p ≡ w
  save-load w h with bind-origin (get c w) at-end h
  ... | (obj , []) , hit , same = cong save (sym (just-inj _ _ same)) ∙ canonical c w hit
  ... | (obj , _ ∷ _) , hit , bad = Empty.rec (¬nothing≡just bad)

open Closed packet public
