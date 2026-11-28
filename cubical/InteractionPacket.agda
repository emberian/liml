{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionPacket where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSetRetract)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Nat using (ℕ; zero; suc; isSetℕ)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
open import Cubical.Data.List.Properties using (isOfHLevelList)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just; map-Maybe)
open import Cubical.Data.Maybe.Properties using (just-inj; ¬nothing≡just)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit; tt)
import OpenImageWire as W
import InteractionMachine as I
import ResidentProtocol as RP
open RP.Signature
open W using (Codec; Words)
open Codec

private
  bind : ∀ {A B : Type} → Maybe A → (A → Maybe B) → Maybe B
  bind nothing f = nothing
  bind (just a) f = f a

  witness : ∀ {A B : Type} (v : Maybe A) (k : A → Maybe B) {b} →
    bind v k ≡ just b → Σ[ a ∈ A ] ((v ≡ just a) × (k a ≡ just b))
  witness nothing k bad = Empty.rec (¬nothing≡just bad)
  witness (just a) k h = a , refl , h

unit-codec : Codec Unit
put unit-codec _ w = w
get unit-codec w = just (tt , w)
roundtrip unit-codec tt w = refl
canonical unit-codec w h = cong snd (sym (just-inj _ _ h))

-- A decidably recognized sublanguage inherits a streaming codec. Its
-- recognizer must justify the original syntax, including the private tail.
restrict : ∀ {A B : Type} (outer : Codec B) (embed : A → B) (select : B → Maybe A)
  (complete : ∀ a → select (embed a) ≡ just a)
  (sound : ∀ b {a} → select b ≡ just a → embed a ≡ b) → Codec A
put (restrict c f r left right) a tail = put c (f a) tail
get (restrict c f r left right) w =
  bind (get c w) λ z → map-Maybe (_, snd z) (r (fst z))
roundtrip (restrict c f r left right) a t =
  cong (λ v → bind v (λ z → map-Maybe (_, snd z) (r (fst z)))) (roundtrip c (f a) t)
  ∙ cong (map-Maybe (_, t)) (left a)
canonical (restrict {A} c f r left right) w {a} {t} hit =
  let z , got , picked = witness (get c w) (λ z → map-Maybe (_, snd z) (r (fst z))) hit
  in recover z got (r (fst z)) refl picked
  where
  recover : ∀ z → get c w ≡ just z → (v : Maybe A) → r (fst z) ≡ v →
    map-Maybe (_, snd z) v ≡ just (a , t) → put c (f a) t ≡ w
  recover z got nothing e bad = Empty.rec (¬nothing≡just bad)
  recover z got (just a') e eq =
    cong (λ v → put c (f (fst v)) (snd v)) (sym (just-inj _ _ eq))
    ∙ cong (λ b → put c b (snd z)) (right (fst z) e) ∙ canonical c w got

-- Faithful word codecs can only represent sets. This is a restriction on
-- the event interface; a resident with discrete events may live over a
-- non-discrete world.
codec-set : ∀ {A : Type} → Codec A → isSet A
codec-set {A} c x y p q = isSetRetract C.save back law (isOfHLevelList 0 isSetℕ) x y p q
  where
  module C = W.Closed c
  fallback : Maybe A → A
  fallback nothing = x
  fallback (just a) = a
  back : Words → A
  back ws = fallback (C.load ws)
  law : ∀ a → back (C.save a) ≡ a
  law a = cong fallback (C.load-save a)

module At (S : RP.Signature ℓ-zero ℓ-zero ℓ-zero) where
  open I using (Live; react; offer)
  module C = I.Cuts {S = S}

  Input : ∀ {s} → Live S s → Type
  Input {s} m = Answer S s (offer m)

  -- A presentation at each actually reachable cut. Off-branch worlds
  -- need no chosen encodings.
  record Cover (F : ∀ {s} → Live S s → Type) {s} (m : Live S s) : Type₁ where
    coinductive
    field
      now : F m
      more : (a : Input m) → Cover F (react m a)
  open Cover public

  Replies Histories : ∀ {s} → Live S s → Type₁
  Replies m = Cover (λ n → Codec (Input n)) m
  Histories m = Cover (λ n → Codec (C.Prefix n)) m

  Steps : ∀ {s} → ℕ → Live S s → Type
  Steps zero m = Unit
  Steps (suc n) m = Σ[ a ∈ Input m ] Steps n (react m a)

  measure : ∀ {s} {m : Live S s} → C.Prefix m → Σ ℕ (λ n → Steps n m)
  measure C.here = zero , tt
  measure (C.event a h) = suc (fst (measure h)) , a , snd (measure h)

  unroll : ∀ {s} {m : Live S s} (n : ℕ) → Steps n m → C.Prefix m
  unroll zero _ = C.here
  unroll (suc n) (a , tail) = C.event a (unroll n tail)

  unroll-measure : ∀ {s} {m : Live S s} (h : C.Prefix m) →
    unroll (fst (measure h)) (snd (measure h)) ≡ h
  unroll-measure C.here = refl
  unroll-measure (C.event a h) = cong (C.event a) (unroll-measure h)

  measure-unroll : ∀ {s} {m : Live S s} (n : ℕ) (v : Steps n m) →
    measure (unroll n v) ≡ (n , v)
  measure-unroll zero tt = refl
  measure-unroll (suc n) (a , tail) = cong
    (λ z → suc (fst z) , a , snd z) (measure-unroll n tail)

  fields : ∀ {s} {m : Live S s} → (n : ℕ) → Replies m → Codec (Steps n m)
  fields zero f = unit-codec
  fields (suc n) f = W.dependent (now f) (λ a → fields n (more f a))

  prefix-codec : ∀ {s} {m : Live S s} → Replies m → Codec (C.Prefix m)
  prefix-codec f = restrict (W.dependent W.word (λ n → fields n f)) measure
    (λ (n , v) → just (unroll n v)) (λ h → cong just (unroll-measure h))
    (λ (n , v) h → cong measure (sym (just-inj _ _ h)) ∙ measure-unroll n v)

  private
    singleton : ∀ {s} {m : Live S s} → Input m → C.Prefix m
    singleton a = C.event a C.here

    one : ∀ {s} {m : Live S s} → C.Prefix m → Maybe (Input m)
    one C.here = nothing
    one (C.event a C.here) = just a
    one (C.event a (C.event _ _)) = nothing

    exact-one : ∀ {s} {m : Live S s} (h : C.Prefix m) {a} → one h ≡ just a → singleton a ≡ h
    exact-one C.here bad = Empty.rec (¬nothing≡just bad)
    exact-one (C.event a C.here) eq = cong singleton (sym (just-inj _ _ eq))
    exact-one (C.event _ (C.event _ _)) bad = Empty.rec (¬nothing≡just bad)

  reply-codec : ∀ {s} {m : Live S s} → Codec (C.Prefix m) → Codec (Input m)
  reply-codec c = restrict c singleton one (λ a → refl) exact-one

  compile : ∀ {s} {m : Live S s} → Replies m → Histories m
  now (compile f) = prefix-codec f
  more (compile f) a = compile (more f a)

  recover : ∀ {s} {m : Live S s} → Histories m → Replies m
  now (recover f) = reply-codec (now f)
  more (recover f) a = recover (more f a)

  -- Requesting a complete archive is also demanding a faithful packet
  -- for every reply at *each* future cut, including a newborn case.
  get-at : ∀ {F : ∀ {s} → Live S s → Type} {s} {m : Live S s} → Cover F m → (h : C.Prefix m) → F (C.resume h)
  get-at f C.here = now f
  get-at f (C.event a h) = get-at (more f a) h

  necessary : ∀ {s} {m : Live S s} → Histories m → (h : C.Prefix m) → isSet (Input (C.resume h))
  necessary f h = codec-set (get-at (recover f) h)
