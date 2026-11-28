{-# OPTIONS --cubical --safe --guardedness #-}
module ScopedOperationFrontierClock where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber; invEq)
open import Cubical.Data.Bool using (Bool; not; not≢const)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Sum.Base using (inr)
import TwoPort as Ports
import TypedHandoff as H
import ResidentProtocol as RP
import ScopedOperation as O
import ScopedOperationSource as Src
import ScopedOperationFrontier as Frontier

Clock = Ports.standard ≡ Ports.standard
Bit = H.Address Ports.standard

data Question : Type₁ where
  record-clock : Question
  confirm : Clock → Question

base : RP.Signature (ℓ-suc ℓ-zero) (ℓ-suc ℓ-zero) (ℓ-suc ℓ-zero)
RP.Signature.World base = Ports.TwoPort
RP.Signature.Command base _ = Question
RP.Signature.Answer base _ record-clock = Clock
RP.Signature.Answer base _ (confirm _) = Bit
RP.Signature.next base _ _ _ = Ports.standard

-- The result names a port at the promised cut. Its law supplies an actual
-- port at the cut where this method returns. A caller can bring it back.
operation : O.Operation Ports.TwoPort
O.Operation.Arg operation _ = Unit*
O.Operation.Reply operation _ _ = Bit
O.Operation.next operation _ _ _ = Ports.standard
O.Operation.Law operation _ _ _ z _ = H.Address z

implementation : (w : Ports.TwoPort) (a : O.Operation.Arg operation w) →
  Src.Source base (O.atEnd operation w a) w
implementation w a = Src.ask record-clock λ p → Src.ask (confirm p) λ b → Src.pure (b , p , b)

private
  module One = Frontier.One base operation
  module P = One.P
  module C = One.C
  module Call = One.Call (λ w a → Src.compile (implementation w a)) Ports.standard tt*

  Result : Ports.TwoPort → Type₁
  Result _ = Bit

-- Both clients send the same lexical request. The old one trusts its nominal
-- result. The replacement reads the independently typed witness at the
-- actual cut and follows the method's own path back to the promised cut.
Caller = (v : O.View operation Ports.standard tt*) → Src.Source (O.Extend base operation) Result Ports.standard

nominal checked : Caller
nominal (z , b , p , h) = Src.pure b
checked (z , b , p , h) = Src.pure (subst H.Address (sym p) h)

source : Caller → Src.Source base Result Ports.standard
source caller = Src.declare operation implementation (Src.ask (inr tt*) caller)

linked : (caller : Caller) → Src.compile (source caller) ≡ Call.run (λ v → Src.compile (caller v))
linked caller = refl

private
  -- close moves the caller program, including a pure return, along the
  -- supplied path. Produce its actual play and an observation of its value.
  moved-return : ∀ {x y} (p : x ≡ y) (b : Bit) →
    C.Obs (P.move {A = Result} p (P.ret b)) (λ v → snd v ≡ b)
  moved-return p b = subst (λ m → C.Obs m (λ v → snd v ≡ b)) (sym same) (tt* , refl)
    where
    same : P.move {A = Result} p (P.ret b) ≡ P.ret b
    same = fromPathP {A = λ i → P.Program Result (p i)} (λ i → P.ret b)

module Captured (p : Clock) (b : Bool) where
  prefix : C.Trace 1 Call.method
  prefix = p , tt*

  private module S = Call.Saved 1 prefix

  -- Only the confirmation of this very clock remains inside the method.
  suffix : S.K.Suffix
  suffix = lift b , tt*

  handoff : S.handoff suffix ≡ (Ports.standard , lift b , p , lift b)
  handoff = refl

  private
    module Old = S.Read (λ v → Src.compile (nominal v)) (λ v → lower (snd v) ≡ b)
    module New = S.Read (λ v → Src.compile (checked v)) (λ v → lower (snd v) ≡ H.readReply p b b)
    old-end = moved-return p (lift b)
    new-end = moved-return p (subst H.Address (sym p) (lift b))

  old-run : P.Play (Src.compile (source nominal))
  old-run = Old.replay (lift b , fst old-end)

  new-run : P.Play (Src.compile (source checked))
  new-run = New.replay (lift b , fst new-end)

  old-prefix : Old.W.inspect 1 Call.method old-run ≡ prefix
  old-prefix = refl
  new-prefix : New.W.inspect 1 Call.method new-run ≡ prefix
  new-prefix = refl

  same-confirmation : fst (snd old-run) ≡ fst (snd new-run)
  same-confirmation = refl

  old-result : lower (P.value (Src.compile (source nominal)) old-run) ≡ b
  old-result = cong (λ v → lower (snd v)) (Old.replay-result (lift b , fst old-end)) ∙ cong lower (snd old-end)

  new-result : lower (P.value (Src.compile (source checked)) new-run) ≡ H.readReply p b b
  new-result = cong (λ v → lower (snd v)) (New.replay-result (lift b , fst new-end)) ∙ cong lower (snd new-end)

  private
    module Edit = S.Edit
      (λ v → Src.compile (nominal v)) (λ v → lower (snd v) ≡ b)
      (λ v → Src.compile (checked v)) (λ v → lower (snd v) ≡ H.readReply p b b)

  pinned-old : fiber Edit.Old.receipt suffix
  pinned-old = invEq (Edit.Old.at-receipt suffix) (fst old-end , cong lower (snd old-end))

  -- Rejoining the old archive preserves its exact method receipt and
  -- supplies the new caller's result proof at the end of its actual run.
  rejoined : fiber Edit.New.receipt (Edit.Old.receipt (fst pinned-old))
  rejoined = invEq (Edit.rejoin (fst pinned-old))
    (subst Edit.New.Branch (sym (snd pinned-old)) (fst new-end , cong lower (snd new-end)))

-- The same confirmation at exchange and at rest distinguishes a caller
-- that consumes the saved path from a caller that only reads the reply.
stationary : (b : Bool) → lower (P.value (Src.compile (source checked)) (Captured.new-run refl b)) ≡ b
stationary b = Captured.new-result refl b ∙ H.reply-stationary b b

swapped : (b : Bool) → lower (P.value (Src.compile (source checked)) (Captured.new-run Ports.swap b)) ≡ not b
swapped b = Captured.new-result Ports.swap b ∙ H.reply-swapped b b

replacement-observable : (b : Bool) →
  lower (P.value (Src.compile (source checked)) (Captured.new-run Ports.swap b)) ≡
  lower (P.value (Src.compile (source nominal)) (Captured.old-run Ports.swap b)) → ⊥
replacement-observable b eq = not≢const b (sym (swapped b) ∙ eq ∙ Captured.old-result Ports.swap b)
