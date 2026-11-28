{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionPacketAudit where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
open import Cubical.Data.List.Properties using (++-unit-r)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing; map-Maybe)
open import Cubical.Data.Maybe.Properties using (just-inj; ¬nothing≡just)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Unit.Base using (Unit; tt)
import OpenImageWire as W
import InteractionMachine as I
import InteractionPacket as P
import ResidentProtocol as RP

-- Every delivery is one complete packet. Its interpretation depends on
-- the current offer and therefore on the entire earlier typed history.
module At (S : RP.Signature ℓ-zero ℓ-zero ℓ-zero) where
  open P.At S
  open I using (Live; offer; react)
  Tape = List W.Words

  at-cut : ∀ {s} {m : Live S s} → Replies m → (h : C.Prefix m) → Replies (C.resume h)
  at-cut f C.here = f
  at-cut f (C.event a h) = at-cut (more f a) h

  emit : ∀ {s} {m : Live S s} → Replies m → C.Prefix m → Tape
  emit f C.here = []
  emit f (C.event a h) = W.Closed.save (now f) a ∷ emit (more f a) h

  append-emit : ∀ {s} {m : Live S s} (f : Replies m) (h : C.Prefix m)
    (q : C.Prefix (C.resume h)) → emit f (C.append h q) ≡ emit f h ++ emit (at-cut f h) q
  append-emit f C.here q = refl
  append-emit f (C.event a h) q = cong (_ ∷_) (append-emit (more f a) h q)

  private
    bind : ∀ {A B : Type} → Maybe A → (A → Maybe B) → Maybe B
    bind nothing f = nothing
    bind (just a) f = f a

  parse : ∀ {s} {m : Live S s} → Replies m → Tape → Maybe (C.Prefix m)
  parse f [] = just C.here
  parse f (w ∷ ws) = bind (W.Closed.load (now f) w) λ a →
    map-Maybe (C.event a) (parse (more f a) ws)

  parse-emit : ∀ {s} {m : Live S s} (f : Replies m) (h : C.Prefix m) →
    parse f (emit f h) ≡ just h
  parse-emit f C.here = refl
  parse-emit f (C.event a h) =
    cong (λ v → bind v (λ b → map-Maybe (C.event b) (parse (more f b) (emit (more f a) h))))
      (W.Closed.load-save (now f) a) ∙ cong (map-Maybe (C.event a)) (parse-emit (more f a) h)

  unique : ∀ {s} {m : Live S s} (f : Replies m) (p q : C.Prefix m) →
    emit f p ≡ emit f q → p ≡ q
  unique f p q same = just-inj _ _ (sym (parse-emit f p) ∙ cong (parse f) same ∙ parse-emit f q)

  -- On refusal the first unread packet has *no* typed origin at this
  -- reached offer. Changing its interpretation requires a changed cut.
  Stop : ∀ {s} {m : Live S s} → Replies m → Tape → Type
  Stop f [] = Unit
  Stop {m = m} f (w ∷ _) = (a : Input m) → W.Closed.save (now f) a ≡ w → ⊥

  record Result {s} {m : Live S s} (f : Replies m) (tape : Tape) : Type where
    constructor stopped
    field
      history : C.Prefix m
      unread : Tape
      partition : emit f history ++ unread ≡ tape
      reason : Stop (at-cut f history) unread

  private
    step : ∀ {s} {m : Live S s} (f : Replies m) {w ws} (a : Input m) →
      W.Closed.save (now f) a ≡ w → Result (more f a) ws → Result f (w ∷ ws)
    step f a same (stopped tail rest part why) =
      stopped (C.event a tail) rest (cong₂ _∷_ same part) why

  -- Executable, without equality tests on worlds, offers or replies.
  -- Capture again at 'history' to feed the refused packet to a repair.
  scan : ∀ {s} {m : Live S s} (f : Replies m) (tape : Tape) → Result f tape
  scan f [] = stopped C.here [] refl tt
  scan f (w ∷ ws) = decide (D.load w) refl
    where
    module D = W.Closed (now f)
    decide : (v : Maybe _) → D.load w ≡ v → Result f (w ∷ ws)
    decide nothing eq = stopped C.here (w ∷ ws) refl (λ a seal →
      ¬nothing≡just (sym eq ∙ cong D.load (sym seal) ∙ D.load-save a))
    decide (just a) eq = step f a (D.save-load w eq) (scan (more f a) ws)

  -- Any reported refusal rules out *every* remaining typed history with
  -- this leading delivery. The preceding history is itself authentic.
  no-next : ∀ {s} {m : Live S s} (f : Replies m) {w ws} →
    Stop f (w ∷ ws) → (p : C.Prefix m) → emit f p ≡ w ∷ ws → ⊥
  no-next f no C.here eq =
    Empty.rec (empty-cons eq)
    where
    empty-cons : ∀ {a : W.Words} {as} → [] ≡ a ∷ as → ⊥
    empty-cons h = subst (λ { [] → ⊥ → ⊥ ; (_ ∷ _) → ⊥ }) h (λ z → z)
  no-next f no (C.event a p) eq = no a (cong first eq)
    where
    first : Tape → W.Words
    first [] = []
    first (v ∷ _) = v

  complete : ∀ {s} {m : Live S s} (f : Replies m) (ws : Tape) (r : Result f ws) →
    Result.unread r ≡ [] → parse f ws ≡ just (Result.history r)
  complete f ws (stopped h rest part why) empty =
    cong (parse f) (sym part ∙ cong (emit f h ++_) empty ∙ ++-unit-r (emit f h)) ∙ parse-emit f h
