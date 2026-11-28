{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxBoundQuote where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Bool using (Bool; false; true; isSetBool; false≢true)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.Data.Empty.Base using (⊥)
import Cubical.HITs.PropositionalTruncation as Tr
import ConversionSyntaxReflected as C
import ConversionSyntaxRelation
import EffectFiniteObservation
import ReflectedFreeTheorems
import ReflectedProgram
import ReflectedRelationBase as B
import RelationalPlay
import ResidentProtocol as RP

private
  module Interface = ReflectedProgram.ClockReceipt
  module RR = ConversionSyntaxRelation.Over Unit (λ _ _ → Unit)
  module O = RR.O
  module S = RR.S
  module Src = RR.Src
  module Free = ReflectedFreeTheorems.For Unit (λ _ _ → Unit)

-- Lifting total answer comparison to complete receipts also preserves every
-- command observation respected by the relation. Keeping the indices general
-- lets this recursion compute when the related programs are transported.
module Word {w c r} (S : RP.Signature w c r) {m} {E : Type m}
            (mark : ∀ {x} → RP.Signature.Command S x → E) where
  private module P = RP.Protocol S
  trace : ∀ {a x} {A : P.World → Type a} (p : P.Program A x) → P.Play p → List E
  trace (P.ret _) _ = []
  trace (P.call o k) (v , ρ) = mark o ∷ trace (k v) ρ

module Receipts {w c r w′ c′ r′ e a b j} (S : RP.Signature w c r) (U : RP.Signature w′ c′ r′)
    (B : RelationalPlay.Between.Bridge S U e) (A : RP.Signature.World S → Type a)
    (D : RP.Signature.World U → Type b)
    (V : ∀ {x y} → RelationalPlay.Between.Bridge.WorldR B x y → A x → D y → Type j) where
  module L = RP.Protocol S
  module R = RP.Protocol U
  open RelationalPlay.Between.Bridge B
  module T = RelationalPlay.Between.Lifted S U B V

  Total = ∀ {x y s o u} (d : CommandR {x} {y} s o u) (v : L.Answer x o) (w : R.Answer y u) → AnswerR d v w

  all-plays : Total → ∀ {x y s p q} (d : T.ProgramR {x} {y} s p q)
              (ρ : L.Play p) (τ : R.Play q) → T.PlayR d ρ τ
  all-plays total (T.retR result) _ _ = tt*
  all-plays total (T.callR op k) (v , ρ) (w , τ) =
    let a = total op v w in a , all-plays total (k v w a) ρ τ

  module Marks {m} {E : Type m} (left : ∀ {x} → L.Command x → E)
               (right : ∀ {x} → R.Command x → E) where
    module Left = Word S left
    module Right = Word U right

    Respects = ∀ {x y s o u} → CommandR {x} {y} s o u → left o ≡ right u

    same-trace : Total → Respects → ∀ {x y s p q} (d : T.ProgramR {x} {y} s p q)
                 (ρ : L.Play p) (τ : R.Play q) → Left.trace p ρ ≡ Right.trace q τ
    same-trace total respects (T.retR _) _ _ = refl
    same-trace total respects (T.callR op k) (v , ρ) (w , τ) i =
      respects op i ∷ same-trace total respects (k v w (total op v w)) ρ τ i

-- The same one-query interface works for every inhabited ticket type.
-- In this environment the resident has a warrant and no Boolean-valued
-- classifier for the opaque reply. The target Agda program may use one.
module Opaque (X : Type₀) (warrant : X) where
  ground : O.Ground ℓ-zero
  O.Ground.World ground = Unit
  O.Ground.Ticket ground _ = X
  O.Ground.policy ground _ _ = tt
  O.Ground.point ground _ = tt
  O.Ground.edge ground _ _ _ = refl

  module R = Src.Run ground
  module P = R.L.P
  module Rel = RR.For ground ground (Free.indiscrete ground ground)
  open Interface using (Γ; clock; permit; route)

  out = S.bool (S.names Γ)
  env : R.M.Env Γ
  env = tt* , warrant
  env-related : Rel.K.envR Γ env env
  env-related = tt* , tt*
  module T = Rel.T out {env} {env} env-related

  Result : Unit → Type₀
  Result w = R.M.El out (env , w)

  -- Even two distinct replies to the same query can occur in related
  -- executions. A clock instruction similarly accepts its unique reply.
  all-answers : ∀ {x y s o u} (d : Rel.Related {x} {y} s o u)
                (v : R.Response x o) (w : R.Response y u) → Rel.replyR d v w
  all-answers (Rel.at-port tag evidence) _ _ = tt*
  all-answers (Rel.at-path point square) _ _ = tt*

  module Compare = Receipts R.signature R.signature Rel.bridge Result Result (Rel.Old.resultR out {env} {env} env-related)

  UniformResult : P.Program Result tt → Type₀
  UniformResult p = (ρ τ : P.Play p) → lower (P.value p ρ) ≡ lower (P.value p τ)

  -- Quantifies over every reflected program, including lets, branches,
  -- key conversions, and requests at either channel.
  uniform : (s : Src.Code Γ clock out) → UniformResult (R.run s env)
  uniform s ρ τ = B.sameBit (lower (T.valueR {d = d} {ρ = ρ} {τ = τ} (Compare.all-plays all-answers d ρ τ)))
    where d = Rel.fundamental s {env} {env} env-related

  query : R.Op tt
  query = R.query C.instrument
    (R.M.val-key clock env , R.M.val permit env , λ v → R.M.val-key route (env , v))

  tree : (X → Bool) → P.Program Result tt
  tree f = P.call query (λ v → P.ret (lift (f v)))

  module Finite = EffectFiniteObservation.For R.signature Result

  one-visible-call : (f : X → Bool) → Finite.Bounds 2 (tree f)
  one-visible-call _ _ = tt*

  Quotes : (X → Bool) → Type₀
  Quotes f = Σ[ s ∈ Src.Code Γ clock out ] R.run s env ≡ tree f

  Constant : (X → Bool) → Type₀
  Constant f = (u v : X) → f u ≡ f v

  quotes-constant : (f : X → Bool) → Quotes f → Constant f
  quotes-constant f (s , equality) u v =
    subst UniformResult equality (uniform s) (u , tt*) (v , tt*)

  literal : Bool → Src.Code Γ clock out
  literal b = Src.ask C.instrument clock permit route
    (Src.returnᶜ (S.inst (S.inst (S.bit b) (S.lift-name S.drop)) (S.plug route)))

  constant-quotes : (f : X → Bool) → Constant f → Quotes f
  constant-quotes f same = literal (f warrant) ,
    cong (P.call query) (funExt λ v → cong (λ b → P.ret (lift b)) (same warrant v))

  exact : (f : X → Bool) → Tr.∥ Quotes f ∥₁ ≃ Constant f
  exact f = propBiimpl→Equiv Tr.squash₁ prop (Tr.rec prop (quotes-constant f))
    (λ same → Tr.∣ constant-quotes f same ∣₁)
    where prop = isPropΠ λ u → isPropΠ λ v → isSetBool (f u) (f v)

  data Event : Type₀ where
    request : C.Channel → Event
    tick : Event

  mark : ∀ {x} → R.Op x → Event
  mark (R.query tag _) = request tag
  mark (R.travel _ _) = tick

  module Observation = Compare.Marks mark mark
  open Observation.Left public using (trace)

  same-event : ∀ {x y s o u} → Rel.Related {x} {y} s o u → mark o ≡ mark u
  same-event (Rel.at-port tag _) = refl
  same-event (Rel.at-path _ _) = refl

  -- Opaque replies cannot select a clock crossing or change the observed
  -- channel. The chronologically ordered word is fixed for this environment.
  UniformTrace : P.Program Result tt → Type₀
  UniformTrace p = (ρ τ : P.Play p) → trace p ρ ≡ trace p τ

  uniform-trace : (s : Src.Code Γ clock out) → UniformTrace (R.run s env)
  uniform-trace s = Observation.same-trace all-answers same-event (Rel.fundamental s {env} {env} env-related)

  module ClockChoice where
    after : Bool → P.Program Result tt
    after false = P.ret (lift false)
    after true = P.call (R.travel tt refl) (λ _ → P.ret (lift false))

    decision : (X → Bool) → P.Program Result tt
    decision f = P.call query (λ v → after (f v))

    tail-play : (b : Bool) → P.Play (after b)
    tail-play false = tt*
    tail-play true = tt* , tt*

    bounded : (f : X → Bool) → Finite.Bounds 3 (decision f)
    bounded f v with f v
    ... | false = tt*
    ... | true = λ _ → tt*

    private
      tail-result : (b : Bool) (ρ : P.Play (after b)) → lower (P.value (after b) ρ) ≡ false
      tail-result false _ = refl
      tail-result true _ = refl

      crossed : List Event → Bool
      crossed (_ ∷ tick ∷ _) = true
      crossed _ = false

      reads-choice : (b : Bool) → crossed (mark query ∷ trace (after b) (tail-play b)) ≡ b
      reads-choice false = refl
      reads-choice true = refl

    same-outcome : (f : X → Bool) (ρ : P.Play (decision f)) → lower (P.value (decision f) ρ) ≡ false
    same-outcome f (v , ρ) = tail-result (f v) ρ

    QuotesClock : (X → Bool) → Type₀
    QuotesClock f = Σ[ s ∈ Src.Code Γ clock out ] R.run s env ≡ decision f

    clock-constant : (f : X → Bool) → QuotesClock f → Constant f
    clock-constant f (s , equality) v w =
      sym (reads-choice (f v)) ∙
      cong crossed (subst UniformTrace equality (uniform-trace s)
                     (v , tail-play (f v)) (w , tail-play (f w))) ∙
      reads-choice (f w)

    private
      source : Bool → Src.Code Γ clock out
      source false = literal false
      source true = Src.ask C.instrument clock permit route
        (Src.cross route refl
          (Src.returnᶜ (S.inst (S.inst (S.bit false) (S.lift-name S.drop)) (S.plug route))))

      source-meaning : (b : Bool) → R.run (source b) env ≡ decision (λ _ → b)
      source-meaning false = refl
      source-meaning true = refl

    clock-quotes : (f : X → Bool) → Constant f → QuotesClock f
    clock-quotes f same = source (f warrant) , source-meaning (f warrant) ∙
      cong (P.call query) (funExt λ v → cong after (same warrant v))

    exact-clock : (f : X → Bool) → Tr.∥ QuotesClock f ∥₁ ≃ Constant f
    exact-clock f = propBiimpl→Equiv Tr.squash₁ prop (Tr.rec prop (clock-constant f))
      (λ same → Tr.∣ clock-quotes f same ∣₁)
      where prop = isPropΠ λ u → isPropΠ λ v → isSetBool (f u) (f v)

module BooleanReply where
  open Opaque Bool false
  echo = tree (λ b → b)

  bounded : Finite.Bounds 2 echo
  bounded = one-visible-call (λ b → b)

  no-quotation : Quotes (λ b → b) → ⊥
  no-quotation source = false≢true (quotes-constant (λ b → b) source false true)


  -- The answer and the final world coincide for the two runs. Only the
  -- exposed travel instruction separates them.
  no-conditional-tick : ClockChoice.QuotesClock (λ b → b) → ⊥
  no-conditional-tick source = false≢true (ClockChoice.clock-constant (λ b → b) source false true)
