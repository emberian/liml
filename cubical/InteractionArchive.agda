{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionArchive where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
open import Cubical.Data.Bool using (Bool; true; false; not; false≢true; true≢false)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.List.Base using (List; []; _∷_)
import ResidentProtocol as RP
open RP.Signature
open import InteractionMachine
import InteractionFeedback
import InteractionSocket

-- A portable family is closed under reaction. Its packets can be
-- decoded at a specified world. There is no serializer premise on the
-- much larger semantic type of all Live values.
module Portable {ℓ k p} (S : RP.Signature ℓ ℓ ℓ) (Code : World S → Type k)
                (label : ∀ {s} → Code s → Command S s)
                (step : ∀ {s} (c : Code s) (a : Answer S s (label c)) → Code (next S s (label c) a))
                (Packet : Type p) (save : ∀ {s} → Code s → Packet)
                (open-at : (s : World S) → Packet → Maybe (Code s))
                (roundtrip : ∀ {s} (c : Code s) → open-at s (save c) ≡ just c) where
  private module U = InteractionFeedback.Unfold S Code label step
  open U using (run)
  private module C = Cuts {S = S}

  code-at : ∀ {s} (c : Code s) (h : C.Prefix (run c)) → Code (C.cut h)
  code-at c C.here = c
  code-at c (C.event a h) = code-at (step c a) h

  future : ∀ {s} (c : Code s) (h : C.Prefix (run c)) → run (code-at c h) ≡ C.resume h
  future c C.here = refl
  future c (C.event a h) = future (step c a) h

  record Archive {s} (m : Live S s) : Type (ℓ-max p (ℓ-max k ℓ)) where
    constructor archived
    field
      packet : Packet
      state : Code s
      opens : open-at s packet ≡ just state
      realizes : run state ≡ m

  save-cut : ∀ {s} (c : Code s) (h : C.Prefix (run c)) → Archive (C.resume h)
  save-cut c h = archived (save d) d (roundtrip d) (future c h)
    where d = code-at c h

  -- Transport along the admitted implementation path before following
  -- the user's actual events. The public cut can depend on those events.
  resave : ∀ {s} {m : Live S s} → Archive m → (h : C.Prefix m) → Archive (C.resume h)
  resave (archived _ c _ same) =
    subst (λ n → (h : C.Prefix n) → Archive (C.resume h)) same (save-cut c)

module Obstructions where
  interface : Type → RP.Signature ℓ-zero ℓ-zero ℓ-zero
  World (interface A) = Unit
  Command (interface A) _ = Bool
  Answer (interface A) _ _ = A
  next (interface A) _ _ _ = tt

  opposite : (b : Bool) → not b ≡ b → ⊥
  opposite false = true≢false
  opposite true = false≢true

  -- Even depth one can have unbounded branching. Given any decoder
  -- pick the packet itself as the input on which its candidate disagrees.
  module OneEvent (Packet : Type) (decode : Packet → Live (interface Packet) tt) where
    answer : Bool → Live (interface Packet) tt
    offer (answer b) = b
    react (answer b) _ = answer b

    diagonal : Live (interface Packet) tt
    offer diagonal = false
    react diagonal p = answer (not (offer (react (decode p) p)))

    differs-after-one : (p : Packet) → offer (react diagonal p) ≡ offer (react (decode p) p) → ⊥
    differs-after-one p = opposite _

    unencodable : (p : Packet) → diagonal ≡ decode p → ⊥
    unencodable p e = differs-after-one p (cong (λ m → offer (react m p)) e)

  -- At the opposite extreme there is one possible input per round.
  -- Any enumeration of putative decodings misses this single live screen,
  -- at a finite distinguishing time that depends on the chosen packet.
  module OneButton (enumerate : ℕ → Live (interface Unit) tt) where
    peek : ℕ → Live (interface Unit) tt → Bool
    peek zero m = offer m
    peek (suc n) m = peek n (react m tt)

    stream : (ℕ → Bool) → Live (interface Unit) tt
    offer (stream bits) = bits zero
    react (stream bits) _ = stream (λ n → bits (suc n))

    index : (n : ℕ) (bits : ℕ → Bool) → peek n (stream bits) ≡ bits n
    index zero bits = refl
    index (suc n) bits = index n (λ k → bits (suc k))

    bits : ℕ → Bool
    bits n = not (peek n (enumerate n))
    diagonal = stream bits

    unencodable : (n : ℕ) → diagonal ≡ enumerate n → ⊥
    unencodable n h = opposite _ (sym (index n bits) ∙ cong (peek n) h)

-- The button from the live socket really does have a portable fragment.
-- Save both the current display and the wire's next routing choice. Every
-- future reopening is covered; a screenshot with only the display fails.
module ButtonArchive where
  private module B = InteractionSocket.Button
  State : Unit → Type
  State _ = Bool × Bool

  label : ∀ {s} → State s → Command B.button s
  label (visible , next-choice) = visible

  step : ∀ {s} → State s → Unit → State tt
  step (visible , next-choice) _ = next-choice , not next-choice

  Packets = List ℕ
  word : Bool → ℕ
  word false = 0
  word true = 1
  encode : Bool × Bool → Packets
  encode (v , b) = word v ∷ word b ∷ []
  read : Unit → Packets → Maybe (Bool × Bool)
  read _ (0 ∷ 0 ∷ []) = just (false , false)
  read _ (0 ∷ 1 ∷ []) = just (false , true)
  read _ (1 ∷ 0 ∷ []) = just (true , false)
  read _ (1 ∷ 1 ∷ []) = just (true , true)
  read _ _ = nothing
  inverse : (c : Bool × Bool) → read tt (encode c) ≡ just c
  inverse (false , false) = refl
  inverse (false , true) = refl
  inverse (true , false) = refl
  inverse (true , true) = refl

  module U = InteractionFeedback.Unfold B.button State label step
  module P = Portable B.button State label step Packets encode read inverse

  implements : (v b : Bool) → U.run {s = tt} (v , b) ≡ attach (B.choose b) (B.store v)
  offer (implements v b i) = v
  react (implements v b i) _ = implements b (not b) i

  carried : (v b : Bool) → P.Archive (attach (B.choose b) (B.store v))
  carried v b = P.archived (encode (v , b)) (v , b) (inverse (v , b)) (implements v b)

  reopen-any-clicks : (v b : Bool) (h : Cuts.Prefix (attach (B.choose b) (B.store v)))
    → P.Archive (Cuts.resume h)
  reopen-any-clicks v b = P.resave (carried v b)
