{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedRequestLineage where

open import Cubical.Foundations.Prelude hiding (Sub; comp; empty)
open import Cubical.Data.Int using (ℤ; _+_)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
import Cubical.HITs.S1.Base as Circle
import ReflectedRelationBase
import ReflectedWinding as W
import ReflectedRequestComputability

module O = ReflectedRelationBase.Over Unit (λ _ _ → Unit)
clock : O.Ground ℓ-zero
clock = record { World = Circle.S¹ ; Ticket = Circle.helix ; policy = λ _ q → q
               ; point = λ _ → Circle.base ; edge = λ _ _ _ → Circle.loop }
module C = ReflectedRequestComputability.For Unit (λ _ _ → Unit) clock
module N = C.N
module V = C.V
module M = C.M
module P = M.P
open O.S

baseKey : Key empty
baseKey = atom tt

-- The ambient context supplies the original policy witness.
Γ = empty ▻ reply (gate baseKey baseKey)
q : Key Γ
q = at baseKey drop
w : Tm Γ (reply (gate q q))
w = N.cast (cong reply (gate-pull baseKey baseKey drop))
           (N.cast (reply-pull (gate baseKey baseKey) drop) var)

-- The variable bound by the actual request is returned as a ticket.
r : Key (Γ ▻ reply q)
r = at q drop
body : N.Normal (Γ ▻ reply q) r
body = N.give (N.cast (reply-pull q drop) var)
frame : N.Frame q q
frame = w , r , body

turns : ℤ → q ≡ q
turns n = cong (λ k → at k drop) (W.Closed.replay n)

packet : (n : ℤ) → I → N.Normal Γ q
packet n i = N.issue (subst-filler (N.Frame q) (turns n) frame i)

actual : (n z : ℤ) → I → P.Program Circle.helix Circle.base
actual n z i = M.execute (N.emit (N.reindex (packet n i) ident)) (tt* , z)

stamp : ∀ {x} (a : P.Program Circle.helix x) → Circle.helix (C.first a)
stamp (P.ret v) = v
stamp (P.call (q , w , r) k) = w

-- This reads the warrant on the execution of the emitted syntax. The
-- normalizer has eliminated the rekey and identity-substitution nodes.
-- Their actual conversion path still moves the indexed token by n.
read-clock : (n z : ℤ) → Circle.winding (λ i → C.first (actual n z i)) ≡ n
read-clock n z = W.Closed.count-replay n

emitted-warrant : (n z : ℤ) → stamp (actual n z i1) ≡ stamp (actual n z i0) + n
emitted-warrant n z =
  sym (fromPathP (λ i → stamp (actual n z i))) ∙ W.Closed.carry-replay n (stamp (actual n z i0))

origin-warrant : (n z : ℤ) → stamp (actual n z i0) ≡ z
origin-warrant n z = V.permit-value q q ident w (tt* , z)
  ∙ sym (V.cast-value (cong reply (gate-pull baseKey baseKey drop))
                     (N.cast (reply-pull (gate baseKey baseKey) drop) var) (tt* , z))
  ∙ sym (V.cast-value (reply-pull (gate baseKey baseKey) drop) var (tt* , z))

final-warrant : (n z : ℤ) → stamp (actual n z i1) ≡ z + n
final-warrant n z = emitted-warrant n z ∙ cong (_+ n) (origin-warrant n z)

source : ℤ → C.C.Expr Γ (at q ident)
source n = C.C.close (C.C.change q q (turns n) w r (C.C.quoteNF body)) ident

compiled : (n z : ℤ) → M.execute (N.emit (C.C.readback (source n))) (tt* , z) ≡ actual n z i1
compiled n z = refl
