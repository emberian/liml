{-# OPTIONS --cubical --safe --guardedness #-}
module CertifiedClockProgramRequest where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; _·_)
open import Cubical.Data.List.Base using ([]; _∷_)
import ClockProofTransformer as P
open import OpenImageWire using (Words)
import ClockProofWire as Code
import ClockProofWireMachine as N
import CompiledClockProgramRegraft as C
import ReflectedRequestClockSheetSource as S
import ReflectedRequestClockSheets as W
import ReflectedFaceRegraft as F
import ReflectedClockProofProgram as T
import RequestClockSheets as R

-- One independently supplied proof from the upper resident, its finite
-- coordinate at the installed cut, and the evidence binding the two.
-- The coordinate is allowed to be computed by another program.
record Receipt : Type where
  constructor measured
  field
    offered : T.Offered
    winding : ℤ
    at-cut : T.original offered ≡ winding
open Receipt

from-peer : T.Offered → Receipt
from-peer p = measured p (T.original p) refl

named : ℤ → Receipt
named n = measured (T.source n) n (T.source-value n)

receive : P.Program → Receipt → ℤ
receive f r = R.read-delivery (W.install (S.M.val (T.transform f (offered r)) tt*))

callback : (f : P.Program) (r : Receipt) → receive f r ≡ N.output f (winding r)
callback f r = T.replay f (offered r) ∙ cong₂ _·_ (P.computes f) (at-cut r)

regraft : (f : P.Program) (r : Receipt) →
  F.install (T.transform f (offered r)) ≡ F.install (S.emit (N.output f (winding r)))
regraft f r = C.select f (offered r) ∙ cong (λ n → F.install (S.emit (N.output f n))) (at-cut r)

run : P.Program → Receipt → Words
run f r = N.encode (N.run-packet f (winding r))

compare : P.Program → Receipt → P.Program → Receipt → Words
compare f r g s = N.encode (N.compare-packet f (winding r) g (winding s))

run-sound : (f : P.Program) (r : Receipt) →
  N.machine (run f r) ≡ 1 ∷ Code.zig (P.score f) ∷ Code.zig (receive f r) ∷ []
run-sound f r = N.accepts (N.run-packet f (winding r))
  ∙ cong (λ n → 1 ∷ Code.zig (P.score f) ∷ Code.zig n ∷ []) (sym (callback f r))

compare-sound : (f : P.Program) (r : Receipt) (g : P.Program) (s : Receipt) →
  N.machine (compare f r g s) ≡ N.compare-response (receive f r) (receive g s)
compare-sound f r g s = N.accepts (N.compare-packet f (winding r) g (winding s))
  ∙ cong₂ N.compare-response (sym (callback f r)) (sym (callback g s))

-- Executable packet exports carry one actual peer reply. Choosing
-- stay or using that same reply twice changes which merger it permits.
same-receipt-request : Words
same-receipt-request = compare P.stay (named (pos 1)) (P.then P.incoming P.incoming) (named (pos 1))

negative-request : Words
negative-request = run (P.reverse (P.then P.incoming P.incoming)) (named (negsuc 2))
