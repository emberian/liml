{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionMachine where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import ResidentProtocol as RP
open RP using (Signature)
open Signature

private variable ℓ : Level

-- The outward offer can be a rendered surface, a session command, or a
-- bundle of live ports. Its type selects precisely the admissible inputs.
record Live (S : Signature ℓ ℓ ℓ) (s : World S) : Type ℓ where
  coinductive
  field
    offer : Command S s
    react : (a : Answer S s offer) → Live S (next S s offer a)
open Live public

-- A wire is itself a continuing interaction. Its residual can depend on
-- the offered inner interface AND the actual outer event. Capturing it
-- preserves private routing state even when consecutive offers coincide.
record Wire (S T : Signature ℓ ℓ ℓ) (s : World S) (t : World T) : Type ℓ where
  coinductive
  field
    publish : Command S s → Command T t
    route : (o : Command S s) → Answer T t (publish o) → Answer S s o
    rewire : (o : Command S s) (a : Answer T t (publish o))
          → Wire S T (next S s o (route o a)) (next T t (publish o) a)
open Wire public

module _ {S T : Signature ℓ ℓ ℓ} where
  attach : ∀ {s t} → Wire S T s t → Live S s → Live T t
  offer (attach w m) = publish w (offer m)
  react (attach w m) a = attach (rewire w (offer m) a) (react m (route w (offer m) a))

direct : {S : Signature ℓ ℓ ℓ} (s : World S) → Wire S S s s
publish (direct _) o = o
route (direct _) o a = a
rewire (direct _) o a = direct _

infixr 16 _▷ʷ_
_▷ʷ_ : {S T U : Signature ℓ ℓ ℓ} {s : World S} {t : World T} {u : World U}
     → Wire S T s t → Wire T U t u → Wire S U s u
publish (c ▷ʷ d) o = publish d (publish c o)
route (c ▷ʷ d) o a = route c o (route d (publish c o) a)
rewire (c ▷ʷ d) o a = rewire c o (route d (publish c o) a) ▷ʷ rewire d (publish c o) a

-- Equal live behaviors includes their infinite reactive tails.
attach-direct : {S : Signature ℓ ℓ ℓ} {s : World S} (m : Live S s) → attach (direct s) m ≡ m
offer (attach-direct m i) = offer m
react (attach-direct m i) a = attach-direct (react m a) i

attach-compose : {S T U : Signature ℓ ℓ ℓ} {s : World S} {t : World T} {u : World U}
   (c : Wire S T s t) (d : Wire T U t u) (m : Live S s)
   → attach (c ▷ʷ d) m ≡ attach d (attach c m)
offer (attach-compose c d m i) = publish d (publish c (offer m))
react (attach-compose c d m i) a =
  attach-compose (rewire c (offer m) b) (rewire d (publish c (offer m)) a)
                 (react m (route c (offer m) b)) i
  where b = route d (publish c (offer m)) a

module Cuts {S : Signature ℓ ℓ ℓ} where
  data Prefix {s : World S} (m : Live S s) : Type ℓ where
    here : Prefix m
    event : (a : Answer S s (offer m)) → Prefix (react m a) → Prefix m

  cut : ∀ {s} {m : Live S s} → Prefix m → World S
  cut {s} here = s
  cut (event a h) = cut h

  resume : ∀ {s} {m : Live S s} (h : Prefix m) → Live S (cut h)
  resume {m = m} here = m
  resume (event a h) = resume h

  append : ∀ {s} {m : Live S s} (p : Prefix m) → Prefix (resume p) → Prefix m
  append here q = q
  append (event a h) q = event a (append h q)

  -- Package the current world with the residual, so the path transports
  -- both when a recipient opens a screenshot of a screenshot.
  recapture : ∀ {s} {m : Live S s} (p : Prefix m) (q : Prefix (resume p))
    → Path (Σ (World S) (Live S)) (cut (append p q) , resume (append p q)) (cut q , resume q)
  recapture here q = refl
  recapture (event a h) q = recapture h q

module Through {S T : Signature ℓ ℓ ℓ} where
  private module Inner = Cuts {S = S}
  private module Outer = Cuts {S = T}

  record Capture {s t} (w : Wire S T s t) (m : Live S s)
                 (p : Outer.Prefix (attach w m)) : Type ℓ where
    field
      received : Inner.Prefix m
      routing : Wire S T (Inner.cut received) (Outer.cut p)
      reopen : attach routing (Inner.resume received) ≡ Outer.resume p

  capture : ∀ {s t} (w : Wire S T s t) (m : Live S s) (p : Outer.Prefix (attach w m))
            → Capture w m p
  Capture.received (capture w m Outer.here) = Inner.here
  Capture.routing (capture w m Outer.here) = w
  Capture.reopen (capture w m Outer.here) = refl
  Capture.received (capture w m (Outer.event a h)) =
    Inner.event (route w (offer m) a) (Capture.received (capture _ _ h))
  Capture.routing (capture w m (Outer.event a h)) = Capture.routing (capture _ _ h)
  Capture.reopen (capture w m (Outer.event a h)) = Capture.reopen (capture _ _ h)

-- A resident may acquire, build and return a live object. Its finite
-- prefix is played through the same protocol as the object it installs.
module Install (S : Signature ℓ ℓ ℓ) where
  private module P = RP.Protocol S

  install : ∀ {s} → P.Program (Live S) s → Live S s
  offer (install (P.ret m)) = offer m
  offer (install (P.call o k)) = o
  react (install (P.ret m)) a = react m a
  react (install (P.call o k)) a = install (k a)

  install-return : ∀ {s} (m : Live S s) → install (P.ret m) ≡ m
  offer (install-return m i) = offer m
  react (install-return m i) a = react m a

  prefix : ∀ {b} {A : World S → Type b} {s} (p : P.Program A s)
    → ((t : World S) → A t → Live S t) → Live S s
  offer (prefix {s = s} (P.ret v) k) = offer (k s v)
  offer (prefix (P.call o f) k) = o
  react (prefix {s = s} (P.ret v) k) a = react (k s v) a
  react (prefix (P.call o f) k) a = prefix (f a) k

  install-bind : ∀ {b} {A : World S → Type b} {s} (p : P.Program A s)
     (k : (t : World S) → A t → P.Program (Live S) t)
     → install (P.bind p k) ≡ prefix p (λ t v → install (k t v))
  offer (install-bind {s = s} (P.ret v) k i) = offer (install (k s v))
  react (install-bind {s = s} (P.ret v) k i) a = react (install (k s v)) a
  offer (install-bind (P.call o f) k i) = o
  react (install-bind (P.call o f) k i) a = install-bind (f a) k i

-- Interleaving offers both surfaces and delivers one addressed event.
-- An idle peer keeps its precise residual (including subscriptions).
infixr 18 _∥_
_∥_ : (S T : Signature ℓ ℓ ℓ) → Signature ℓ ℓ ℓ
World (S ∥ T) = World S × World T
Command (S ∥ T) (x , y) = Command S x × Command T y
Answer (S ∥ T) (x , y) (o , p) = Answer S x o ⊎ Answer T y p
next (S ∥ T) (x , y) (o , p) (inl a) = next S x o a , y
next (S ∥ T) (x , y) (o , p) (inr b) = x , next T y p b

beside : {S T : Signature ℓ ℓ ℓ} {s : World S} {t : World T}
      → Live S s → Live T t → Live (S ∥ T) (s , t)
offer (beside m n) = offer m , offer n
react (beside m n) (inl a) = beside (react m a) n
react (beside m n) (inr b) = beside m (react n b)

independent-reactions : {S T : Signature ℓ ℓ ℓ} {s : World S} {t : World T}
    (m : Live S s) (n : Live T t) (a : Answer S s (offer m)) (b : Answer T t (offer n))
    → react (react (beside m n) (inl a)) (inr b) ≡ react (react (beside m n) (inr b)) (inl a)
independent-reactions m n a b = refl
