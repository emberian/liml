{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionCompilation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
import ResidentProtocol as RP
open RP.Signature
open import InteractionMachine
import InteractionFeedback
import InteractionArchive

private variable ℓ : Level

-- A compiler can choose state and routing representations independently.
-- The types of all three successor codes are fixed by the actual event.
record ProcessCode (S : RP.Signature ℓ ℓ ℓ) : Type (ℓ-suc ℓ) where
  field
    Reg : World S → Type ℓ
    output : ∀ {s} → Reg s → Command S s
    advance : ∀ {s} (c : Reg s) (a : Answer S s (output c)) → Reg (next S s (output c) a)
  module Interpreter = InteractionFeedback.Unfold S Reg output advance
  open Interpreter public using (run)
open ProcessCode

record WireCode (S T : RP.Signature ℓ ℓ ℓ) : Type (ℓ-suc ℓ) where
  field
    Routing : World S → World T → Type ℓ
    outward : ∀ {s t} → Routing s t → Command S s → Command T t
    inbound : ∀ {s t} (w : Routing s t) (o : Command S s) → Answer T t (outward w o) → Answer S s o
    reroute : ∀ {s t} (w : Routing s t) (o : Command S s) (a : Answer T t (outward w o))
      → Routing (next S s o (inbound w o a)) (next T t (outward w o) a)
  unfold : ∀ {s t} → Routing s t → Wire S T s t
  publish (unfold w) o = outward w o
  route (unfold w) o a = inbound w o a
  rewire (unfold w) o a = unfold (reroute w o a)
open WireCode

module Mount {S T : RP.Signature ℓ ℓ ℓ} (P : ProcessCode S) (W : WireCode S T) where
  compiled : ProcessCode T
  Reg compiled t = Σ[ s ∈ World S ] Reg P s × Routing W s t
  output compiled (_ , c , w) = outward W w (output P c)
  advance compiled (_ , c , w) a =
    _ , advance P c (inbound W w (output P c) a) , reroute W w (output P c) a

  correct : ∀ {t} (z : Reg compiled t)
      → run compiled z ≡ attach (unfold W (z .snd .snd)) (run P (z .snd .fst))
  offer (correct (_ , c , w) i) = outward W w (output P c)
  react (correct z i) a = correct (advance compiled z a) i

module RouteChain {S T U : RP.Signature ℓ ℓ ℓ} (W : WireCode S T) (V : WireCode T U) where
  compiled : WireCode S U
  Routing compiled s u = Σ[ t ∈ World T ] Routing W s t × Routing V t u
  outward compiled (_ , w , v) o = outward V v (outward W w o)
  inbound compiled (_ , w , v) o a = inbound W w o (inbound V v (outward W w o) a)
  reroute compiled (_ , w , v) o a =
    _ , reroute W w o (inbound V v (outward W w o) a) , reroute V v (outward W w o) a

  correct : ∀ {s u} (z : Routing compiled s u)
          → unfold compiled z ≡ (unfold W (z .snd .fst) ▷ʷ unfold V (z .snd .snd))
  publish (correct (_ , w , v) i) o = outward V v (outward W w o)
  route (correct (_ , w , v) i) o a = inbound W w o (inbound V v (outward W w o) a)
  rewire (correct z i) o a = correct (reroute compiled z o a) i

-- The wire and inner process may both change state on every event. An
-- unopened packet contains bits for the private world and nested codes;
-- decoding the world determines how the remaining fields can be read.
module ArchiveMount {S T : RP.Signature ℓ ℓ ℓ} (P : ProcessCode S) (W : WireCode S T)
       (X C R : Type ℓ)
       (save-world : World S → X) (read-world : X → Maybe (World S))
       (world-law : (s : World S) → read-world (save-world s) ≡ just s)
       (save-state : ∀ {s} → Reg P s → C) (read-state : (s : World S) → C → Maybe (Reg P s))
       (state-law : ∀ {s} (c : Reg P s) → read-state s (save-state c) ≡ just c)
       (save-wire : ∀ {s t} → Routing W s t → R)
       (read-wire : (s : World S) (t : World T) → R → Maybe (Routing W s t))
       (wire-law : ∀ {s t} (w : Routing W s t) → read-wire s t (save-wire w) ≡ just w) where
  private module M = Mount P W
  Mounted = Reg M.compiled
  Packet = X × C × R
  save : ∀ {t} → Mounted t → Packet
  save (s , c , w) = save-world s , save-state c , save-wire w

  parts : ∀ {t} (s : World S) → Maybe (Reg P s) → Maybe (Routing W s t) → Maybe (Mounted t)
  parts _ nothing _ = nothing
  parts _ (just _) nothing = nothing
  parts s (just c) (just w) = just (s , c , w)

  body : (t : World T) → C → R → Maybe (World S) → Maybe (Mounted t)
  body t c r nothing = nothing
  body t c r (just s) = parts s (read-state s c) (read-wire s t r)
  read : (t : World T) → Packet → Maybe (Mounted t)
  read t (x , c , r) = body t c r (read-world x)

  roundtrip : ∀ {t} (z : Mounted t) → read t (save z) ≡ just z
  roundtrip {t} (s , c , w) = cong (body t (save-state c) (save-wire w)) (world-law s)
                              ∙ cong₂ (parts s) (state-law c) (wire-law w)

  module Image = InteractionArchive.Portable T Mounted (output M.compiled) (advance M.compiled)
                                            Packet save read roundtrip

  -- This prefix belongs to the explicitly wired semantic residents.
  -- The compiled machine can serialize their actual joint residual,
  -- retaining a hidden source world that can change across that prefix.
  capture-composed : ∀ {s t} (c : Reg P s) (w : Routing W s t)
     (h : Cuts.Prefix (attach (unfold W w) (run P c))) → Image.Archive (Cuts.resume h)
  capture-composed {s} c w =
    Image.resave (Image.archived (save z) z (roundtrip z) (M.correct z))
    where z = s , c , w
