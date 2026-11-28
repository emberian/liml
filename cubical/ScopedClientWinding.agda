{-# OPTIONS --cubical --safe --guardedness #-}
module ScopedClientWinding where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool using (Bool; false; true; not; false≢true; isSetBool)
open import Cubical.Data.Int using (ℤ; pos; -_)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (inr)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.Data.Empty.Base using (⊥)
import Cubical.HITs.SetQuotients as Q
open import ReplyUniverse using (Words; RGround; RNat; Addr; address; nat; ground)
import ReplyUniverseProjection as Cut
import ReplyUniverseProtocol as Protocol
import NativeReplyWinding as History
import ScopedOperation as O
import ScopedOperationSource as Src
import ScopedClientInterface as Public

-- Use the same finite receiving cut and the same complete clock-bearing
-- source history under both implementations. A provider chooses which
-- orientation to use when it asks for the candidate's next grant.
module M = Protocol.Model (Cut.Allowed History.table)

orientation : Bool → ℤ → ℤ
orientation true z = z
orientation false z = - z

required : Bool → History.Fixed → _
required side h = History.address-of (orientation side (History.measure (fst h)))

lookup : O.Operation Words
O.Operation.Arg lookup _ = History.Fixed
O.Operation.Reply lookup w h = ℕ
O.Operation.next lookup w h n = n ∷ w
O.Operation.Law lookup w h n z p = Σ[ side ∈ Bool ] M.C.Evidence (address (required side h) w) n

module L = O.One M.signature lookup
Out : Words → Type
Out _ = ℕ

method : Bool → (w : Words) (h : History.Fixed) → Src.Source M.signature (O.atEnd lookup w h) w
method side w h = Src.ask (M.supply (required side h)) λ { (n , grant) → Src.pure (n , refl , side , grant) }

-- The client does not know an implementation, a particular orientation,
-- or the name of a primitive ground row. Its entire call goes through the
-- lexical argument, and it projects only the granted number.
client : ∀ w → History.Fixed → Src.Source (O.Extend M.signature lookup) Out w
client w h = Src.ask (inr h) (λ v → Src.pure (fst (snd v)))

Installed : Type₁
Installed = ∀ w (h : History.Fixed) → Src.Source M.signature (O.atEnd lookup w h) w

link : ∀ {w} → Installed → Src.Source (O.Extend M.signature lookup) Out w → M.P.Program Out w
link provider client = Src.compile (Src.declare lookup provider client)

-- An ordinary interpreter with a late-bound implementation obtains the
-- same entire primitive program for any independently loaded client.
heap : ∀ {w} → L.Method → Src.Source (O.Extend M.signature lookup) Out w → M.P.Program Out w
heap d c = L.close d (Src.compile c)

same-machine : ∀ {w} (d : Installed) (c : Src.Source (O.Extend M.signature lookup) Out w) →
  heap (λ w a → Src.compile (d w a)) c ≡ link d c
same-machine d c = refl

run : ∀ side w → History.Fixed → M.P.Program Out w
run side w h = link (method side) (client w h)

resolved : ∀ side w → History.Fixed → M.P.Program Out w
resolved side w h = M.P.call (M.supply (required side h)) (λ v → M.P.ret (fst v))

whole-run : ∀ side w h → run side w h ≡ resolved side w h
whole-run side w h i = M.P.call (M.supply (required side h)) λ v →
  substRefl {B = M.P.Program Out} (M.P.ret (fst v)) i

-- The test inspects whether the public next field will admit 88. This is
-- the receiving vat's membership predicate on the evaluated address.
candidate : Addr → Bool
candidate nat = true
candidate (ground r k) = Cut.member r k 88 History.table

can-answer : ∀ {w} → M.P.Program Out w → Bool
can-answer (M.P.ret _) = false
can-answer (M.P.call (M.certify _) k) = false
can-answer (M.P.call (M.classify _) k) = false
can-answer {w} (M.P.call (M.supply A) k) = candidate (address A w)

-- The value supplied to each invocation is *literally the same history*
-- with both original dependent proof paths still inside it.
h₅₀ : History.Fixed
h₅₀ = History.run (pos 50) , History.packet-constant (pos 50)

first-stage : History.R.packet (fst h₅₀) ≡ History.words
first-stage = snd h₅₀

flag-at : ∀ side w → can-answer (run side w h₅₀) ≡ side
flag-at true w = cong (λ z → candidate (address (History.address-of z) w)) (History.reads (pos 50))
flag-at false w = cong (λ z → candidate (address (History.address-of (- z)) w)) (History.reads (pos 50))

flag : ∀ side → can-answer (run side [] h₅₀) ≡ side
flag side = flag-at side []

-- On the same cut this is also a distinction between completed replies,
-- even if the observer never sees an address. The database grants exactly
-- (13,50,88); no natural is admitted at (14,49).
granted : M.P.Play (resolved true [] h₅₀)
granted = (88 , subst (λ z → M.C.Evidence (address (History.address-of z) []) 88)
                (sym (History.reads (pos 50))) refl) , tt*

paid : Σ[ ρ ∈ M.P.Play (run true [] h₅₀) ] M.P.value (run true [] h₅₀) ρ ≡ 88
paid = subst (λ p → Σ[ ρ ∈ M.P.Play p ] M.P.value p ρ ≡ 88)
         (sym (whole-run true [] h₅₀)) (granted , refl)

refused : M.P.Play (run false [] h₅₀) → ⊥
refused ρ = false≢true (subst (λ z → M.C.Evidence (address (History.address-of (- z)) []) n)
                       (History.reads (pos 50)) grant)
  where
  got = subst M.P.Play (whole-run false [] h₅₀) ρ
  n = fst (fst got)
  grant = snd (fst got)

-- Tests admit every independently written client in the scoped language,
-- arbitrary registers, and the *whole* typed history. Each client sees the
-- same public interface irrespective of the selected provider.
Test = Σ[ w ∈ Words ] ((History.Fixed → Src.Source (O.Extend M.signature lookup) Out w) × History.Fixed)

launch : Bool → (t : Test) → M.P.Program Out (fst t)
launch side (w , c , h) = link (method side) (c h)

module Interface = Public.Exports Bool Test (λ _ → Bool) (λ _ → isSetBool)
  (λ side t → can-answer (launch side t))

example : Test
example = [] , client [] , h₅₀

-- This usage class of two providers needs exactly one public bit even
-- after the caller receives every path and both grant witnesses.
policy-bit : Interface.Public ≃ Bool
policy-bit = isoToEquiv (iso (Interface.use example) Interface.publish flag
  (Q.elimProp (λ x → Q.squash/ _ _) (λ side → cong Interface.publish (flag side))))

module Code = Interface.Link {b = ℓ-zero} (λ t → M.P.Program Out (fst t)) (λ _ → can-answer) launch (λ _ _ → refl)

module Frozen = Code Unit (λ _ → tt)

no-independently-frozen-compiler : Frozen.Compiler → ⊥
no-independently-frozen-compiler c = false≢true
  (sym (flag false) ∙ Frozen.necessary c false true refl example ∙ flag true)

module Registry = Code Bool (λ side → side)

separately-linked : Registry.Compiler
separately-linked = launch , λ side t → refl

-- The running publisher takes an ordinary external turn *before* the
-- declaration exists. A nonzero setup response reverses its policy. Two
-- publishers with different private bodies can have the identical setup
-- request, response, register row, old source history and evidence table.
select : Bool → ℕ → Bool
select side zero = side
select side (suc _) = not side

publisher : Bool → ∀ w → History.Fixed → Src.Source M.signature Out w
publisher side w h = Src.ask (M.supply RNat) λ { (n , _) →
  Src.declare lookup (method (select side n)) (client (n ∷ w) h) }

native-turn : ∀ side w h → Src.compile (publisher side w h) ≡
  M.P.call (M.supply RNat) (λ n → run (select side (fst n)) (fst n ∷ w) h)
native-turn _ _ _ = refl

-- A heap that knows the installed producer can specialize its own method
-- after receipt of the *very same* setup input, even if no new primitive
-- can be added to its VM.
migrated : Bool → ∀ w → History.Fixed → M.P.Program Out w
migrated side w h = M.P.call (M.supply RNat) λ { (n , _) →
  heap (λ v a → Src.compile (method (select side n) v a)) (client (n ∷ w) h) }

same-rehydration : ∀ side w h → Src.compile (publisher side w h) ≡ migrated side w h
same-rehydration _ _ _ = refl

-- Observe the residual of that actual first external turn, including
-- refusal to continue if the source was waiting on something else.
after-setup : ∀ {w} → ℕ → M.P.Program Out w → Bool
after-setup n (M.P.call (M.supply RNat) k) = can-answer (k (n , tt*))
after-setup n _ = false

same-setup-result : ∀ side n → after-setup n (Src.compile (publisher side [] h₅₀)) ≡ select side n
same-setup-result side n = flag-at (select side n) (n ∷ [])
