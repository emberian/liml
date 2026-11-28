{-# OPTIONS --cubical --safe --guardedness #-}
module ScopedOperationIdentity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq; _∙ₑ_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Bool using (Bool; false; true; not; not≢const; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Unit.Base using (tt*)
import ResidentProtocol as RP
import ScopedOperation as O
import ScopedOperationSource as Src
import TypedHandoff as H
import TwoPort as T

-- The same operation specification can be bound twice. In their common
-- lexical scope the positions distinguish the calls, even on equal
-- arguments. Removing the surrounding binders removes that identity.
module Positions {ℓ : Level} (S : RP.Signature ℓ ℓ ℓ)
                 (op : O.Operation (RP.Signature.World S)) where
  outer = O.Extend S op
  both = O.Extend outer op
  module P = RP.Protocol both

  inherited fresh : ∀ {w} → O.Operation.Arg op w → P.Command w
  inherited a = inl (inr a)
  fresh a = inr a

  is-fresh : ∀ {w} → P.Command w → Bool
  is-fresh (inl _) = false
  is-fresh (inr _) = true

  distinct : ∀ {w} (a b : O.Operation.Arg op w) → inherited a ≡ fresh b → ⊥
  distinct a b p = false≢true (cong is-fresh p)

-- Two definitions share the full dependent ABI. A method must record
-- the clock and raw answer justifying its result at the declared port.
-- The enclosing program asks its first question before choosing which
-- of the two identically typed names will answer its second question.
module Ports where
  module M = H.PortHandoff.M
  module P = M.P
  S = M.signature
  Address = H.Address

  op : O.Operation T.TwoPort
  O.Operation.Arg op w = (w ≡ w) × Address w
  O.Operation.Reply op w _ = Address w
  O.Operation.next op w _ _ = w
  O.Operation.Law op w (_ , warrant) result dest cut =
    Σ[ route ∈ (w ≡ w) ] Σ[ raw ∈ Address w ]
      result ≡ H.PortHandoff.answer w w route warrant raw

  module Names = Positions S op
  module Outer = O.One S op
  module Inner = O.One Names.outer op

  packet : (w : T.TwoPort) → (w ≡ w) → Address w → P.Command w
  packet w route warrant = w , subst Address route warrant , λ _ → w

  stationary : (w : T.TwoPort) (a : O.Operation.Arg op w) → Src.Source S (O.atEnd op w a) w
  stationary w (_ , u) = Src.ask (packet w refl u) λ raw →
    Src.pure (raw , refl , refl , raw , sym (substRefl {B = Address} {x = w} raw))

  routed : (w : T.TwoPort) (a : O.Operation.Arg op w) → Src.Source Names.outer (O.atEnd op w a) w
  routed w (route , u) = Src.ask (inl (packet w route u)) λ raw →
    Src.pure (H.PortHandoff.answer w w route u raw , refl , route , raw , refl)

  Result : T.TwoPort → Type₁
  Result _ = Lift {j = ℓ-suc ℓ-zero} Bool

  first-input second-input : O.Operation.Arg op T.standard
  first-input = refl , lift false
  second-input = T.swap , lift false

  Finish = Src.Source Names.both Result T.standard

  branch : Bool → Finish
  branch false = Src.ask (Names.inherited second-input) λ v → Src.pure (fst (snd v))
  branch true  = Src.ask (Names.fresh second-input) λ v → Src.pure (fst (snd v))

  client : Finish
  client = Src.ask (Names.inherited first-input) λ v → branch (lower (fst (snd v)))

  resident : Src.Source S Result T.standard
  resident = Src.declare op stationary (Src.declare op routed client)

  -- The primitive response to each invocation remains in the play. Both
  -- the pending second primitive and the result after it are explicit.
  second : Bool → P.Program Result T.standard
  second false = P.call (packet T.standard refl (lift false)) P.ret
  second true  = P.call (packet T.standard T.swap (lift false)) λ raw →
    P.ret (H.PortHandoff.answer T.standard T.standard T.swap (lift false) raw)

  direct : P.Program Result T.standard
  direct = P.call (packet T.standard refl (lift false)) λ raw → second (lower raw)

  private
    old : Outer.Method
    old w a = Src.compile (stationary w a)

    new : Inner.Method
    new w a = Src.compile (routed w a)

    branch-run : (b : Bool) → Outer.close old (Inner.close new (Src.compile (branch b))) ≡ second b
    branch-run false i = P.call (packet T.standard refl (lift false)) λ v →
      substRefl {B = P.Program Result} (P.ret v) i
    branch-run true i = P.call (packet T.standard T.swap (lift false)) λ v →
      Outer.close old (substRefl {B = Outer.E.Program Result}
        (Outer.E.ret (H.PortHandoff.answer T.standard T.standard T.swap (lift false) v)) i)

  exact : Src.compile resident ≡ direct
  exact i = P.call (packet T.standard refl (lift false)) λ v →
    (substRefl {B = P.Program Result} (Outer.close old (Inner.close new (Src.compile (branch (lower v)))))
     ∙ branch-run (lower v)) i

  readout : Bool × Bool → Bool
  readout (false , v) = v
  readout (true  , v) = not v

  private
    last : (b : Bool) → P.Play (second b) → Bool
    last false r = lower (fst r)
    last true  r = lower (fst r)

    answer : (b v : Bool) → P.Play (second b)
    answer false v = lift v , tt*
    answer true  v = lift v , tt*

    last-answer : (b v : Bool) → last b (answer b v) ≡ v
    last-answer false _ = refl
    last-answer true  _ = refl

    answer-last : (b : Bool) (r : P.Play (second b)) → answer b (last b r) ≡ r
    answer-last false (v , tt*) = refl
    answer-last true  (v , tt*) = refl

    bits : P.Play direct → Bool × Bool
    bits (v , r) = lower v , last (lower v) r

    hear : Bool × Bool → P.Play direct
    hear (b , v) = lift b , answer b v

    finished : (b : Bool) (r : P.Play (second b)) → lower (P.value (second b) r) ≡ readout (b , last b r)
    finished false r = refl
    finished true  r = H.reply-swapped false (lower (fst r))

    played : (ρ : P.Play direct) → lower (P.value direct ρ) ≡ readout (bits ρ)
    played (v , r) = finished (lower v) r

    read-hear : (s : Bool × Bool) → bits (hear s) ≡ s
    read-hear (b , v) i = b , last-answer b v i

    hear-read : (ρ : P.Play direct) → hear (bits ρ) ≡ ρ
    hear-read (v , r) i = v , answer-last (lower v) r i

  -- Classifies every complete play of the compiled source by both actual
  -- primitive replies, including the reply deciding the surviving scope.
  receipts : P.Play (Src.compile resident) ≃ (Bool × Bool)
  receipts = pathToEquiv (cong P.Play exact) ∙ₑ isoToEquiv (iso bits hear read-hear hear-read)

  result : (ρ : P.Play (Src.compile resident)) →
    lower (P.value (Src.compile resident) ρ) ≡ readout (fst receipts ρ)
  result ρ = (λ i → lower (P.value (exact i) (subst-filler P.Play exact ρ i)))
           ∙ played (subst P.Play exact ρ)

  returns : (s : Bool × Bool) → lower (P.value (Src.compile resident) (invEq receipts s)) ≡ readout s
  returns s = result (invEq receipts s) ∙ cong readout (secEq receipts s)

  -- The same final false is reached after different primitive histories.
  -- The compiled trace still distinguishes them.
  same-outcome : lower (P.value (Src.compile resident) (invEq receipts (false , false)))
    ≡ lower (P.value (Src.compile resident) (invEq receipts (true , true)))
  same-outcome = returns (false , false) ∙ sym (returns (true , true))

  distinct-plays : invEq receipts (false , false) ≡ invEq receipts (true , true) → ⊥
  distinct-plays agree = false≢true (cong fst
    (sym (secEq receipts (false , false)) ∙ cong (fst receipts) agree ∙ secEq receipts (true , true)))

  -- Fix the second invocation's entire surface argument and raw reply.
  -- The first receipt chooses which lexical definition handles it.
  scope-observable : (v : Bool) →
    P.value (Src.compile resident) (invEq receipts (true , v))
    ≡ P.value (Src.compile resident) (invEq receipts (false , v)) → ⊥
  scope-observable v eq = not≢const v (sym (returns (true , v)) ∙ cong lower eq ∙ returns (false , v))
