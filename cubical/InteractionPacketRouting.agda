{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionPacketRouting where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
open import Cubical.Data.Sigma.Base using (_×_)
import OpenImageWire as W
import InteractionMachine as I
import InteractionPacket as P
import InteractionPacketAudit as A
import ResidentProtocol as RP
open RP.Signature
open I using (Live; Wire; offer; react; publish; route; rewire; attach; _▷ʷ_)

Protocol = RP.Signature ℓ-zero ℓ-zero ℓ-zero
Grammar : Protocol → Type
Grammar S = (s : World S) (o : Command S s) → W.Codec (Answer S s o)
Tape = List W.Words

private
  branch : ∀ {A : Type} → W.Words → Tape → Maybe A → (A → Tape × Tape) → Tape × Tape
  branch b bs nothing k = [] , b ∷ bs
  branch _ _ (just a) k = k a

module Language (S : Protocol) (G : Grammar S) where
  open P.At S
  grammar : ∀ {s} (m : Live S s) → Replies m
  now (grammar {s} m) = G s (offer m)
  more (grammar m) a = grammar (react m a)

-- A byte transducer sends inward exactly what the source will consume.
-- Bad input leaves the offending outward packet and all its successors
-- intact. Each accepted event changes the private routing continuation.
module Run {S T : Protocol} (G : Grammar S) (H : Grammar T) where
  packet : ∀ {s t} (m : Live S s) (w : Wire S T s t)
    → Answer T t (publish w (offer m)) → W.Words
  packet {s} m w a = W.Closed.save (G s (offer m)) (route w (offer m) a)

  run : ∀ {s t} (m : Live S s) → Wire S T s t → Tape → Tape × Tape
  run m w [] = [] , []
  run {t = t} m w (b ∷ bs) = branch b bs (W.Closed.load (H t (publish w (offer m))) b) λ a →
    let rest = run (react m (route w (offer m) a)) (rewire w (offer m) a) bs
    in packet m w a ∷ fst rest , snd rest

  private module Inner = A.At S
  private module Outer = A.At T

  -- Compare with the actual dependent capture of the wired source,
  -- including the source prefix induced by this very outward history.
  faithful : ∀ {s t} (m : Live S s) (w : Wire S T s t) (p : I.Cuts.Prefix (attach w m)) →
    run m w (Outer.emit (Language.grammar T H (attach w m)) p) ≡
      (Inner.emit (Language.grammar S G m)
        (I.Through.Capture.received (I.Through.capture w m p)) , [])
  faithful m w I.Cuts.here = refl
  faithful {t = t} m w (I.Cuts.event a p) =
    cong choose (W.Closed.load-save (H t (publish w (offer m))) a)
    ∙ cong (λ r → packet m w a ∷ fst r , snd r)
           (faithful (react m (route w (offer m) a)) (rewire w (offer m) a) p)
    where
    bs = Outer.emit (Language.grammar T H _) p
    choose : Maybe _ → Tape × Tape
    choose v = branch (W.Closed.save (H t (publish w (offer m))) a) bs v λ x → let r = run (react m (route w (offer m) x)) (rewire w (offer m) x) bs
                       in packet m w x ∷ fst r , snd r

-- On a three-language network the outer wire first creates a stream in
-- the private middle language. Fusing the two transducers removes that
-- encoding and decoding, even for arbitrary malformed outward streams.
module Fusion {S T U : Protocol} (G : Grammar S) (H : Grammar T) (K : Grammar U) where
  private module Inner = Run {S = S} {T = T} G H
  private module Outer = Run {S = T} {T = U} H K
  private module Both = Run {S = S} {T = U} G K

  -- The outward emitter can never leave an invalid middle packet for
  -- the inner receiver. Both implementations stop at the *same* raw
  -- outward suffix, not just with the same accepted source events.
  fuse : ∀ {s t u} (m : Live S s) (v : Wire S T s t) (w : Wire T U t u) (bs : Tape) →
    let middle = Outer.run (attach v m) w bs
        inner = Inner.run m v (fst middle)
        joined = Both.run m (v ▷ʷ w) bs
    in (inner , snd middle) ≡ ((fst joined , []) , snd joined)
  fuse m v w [] = refl
  fuse {s = s} {t = t} {u = u} m v w (b ∷ bs) = checked (W.Closed.load codec b)
    where
    o = offer m
    mid = publish v o
    codec = K u (publish w mid)
    continued : (a : Answer U u (publish w mid)) → Live S (next S s o (route v o (route w mid a)))
    continued a = react m (route v o (route w mid a))
    middle : Maybe (Answer U u (publish w mid)) → Tape × Tape
    middle choice = branch b bs choice λ a →
      let r = Outer.run (react (attach v m) (route w mid a)) (rewire w mid a) bs
      in W.Closed.save (H t mid) (route w mid a) ∷ fst r , snd r
    both : Maybe (Answer U u (publish w mid)) → Tape × Tape
    both z = branch b bs z λ a →
      let r = Both.run (continued a) (rewire v o (route w mid a) ▷ʷ rewire w mid a) bs
      in Inner.packet m v (route w mid a) ∷ fst r , snd r
    checked : (choice : Maybe (Answer U u (publish w mid))) →
      (Inner.run m v (fst (middle choice)) , snd (middle choice))
      ≡ ((fst (both choice) , []) , snd (both choice))
    checked nothing = refl
    checked (just a) = cong (λ z → lift-inner z , snd outer-tail)
      (W.Closed.load-save (H t mid) r)
      ∙ cong (λ z → ((Inner.packet m v r ∷ fst (fst z)) , snd (fst z)) , snd z)
             (fuse (continued a) (rewire v o r) (rewire w mid a) bs)
      where
      r = route w mid a
      outer-tail = Outer.run (react (attach v m) r) (rewire w mid a) bs
      lift-inner : Maybe (Answer T t mid) → Tape × Tape
      lift-inner z = branch (W.Closed.save (H t mid) r) (fst outer-tail) z λ a' → let tail = Inner.run (react m (route v o a')) (rewire v o a') (fst outer-tail)
                             in Inner.packet m v a' ∷ fst tail , snd tail
