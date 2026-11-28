{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeReflectedRequest where

open import Cubical.Foundations.Prelude
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeRequestSource as S
import GenerativeGroundSelectors as Q
import GenerativeGroundOwnership as O
import GenerativeReflectedEnvironment as Rep

module For {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  open Rep.For Atom Edge using (Fields; declare-grant; chart; module N; module R)
  open Fields

  record Request (Ω : R.Con) : Type ℓ where
    constructor request
    field
      key : R.Key Ω
      warrant : R.Tm Ω (R.reply key)
      destination : R.Key (Ω R.▻ R.reply key)
      callback : R.Tm (Ω R.▻ R.reply key) (R.reply destination)
  open Request

  cast-grant : ∀ {Γ Ω s} (f : Fields {Γ} s Ω) (v : L.Var Γ L.ticket) {k} →
    O.owner s v ≡ k → R.Tm Ω (R.reply (address f k))
  cast-grant f v eq = subst (λ z → R.Tm _ (R.reply (address f z))) eq (grant f v)

  select : ∀ {Γ Ω} (s : O.Layout Γ) (d : Q.Slots Γ) →
    O.owner s (Q.Slots.permit d) ≡ Q.Slots.key d →
    O.owner (O.ticket s (Q.Slots.key d)) (Q.Slots.callback d) ≡ Q.Slots.destination d →
    Fields s Ω → Request Ω
  select s d owns returns e = request (address e Words.key) (cast-grant e Words.permit owns)
    (address next Words.destination) (cast-grant next Words.callback returns)
    where
    module Words = Q.Slots d
    next = declare-grant e Words.key

  elaborate : ∀ {Γ Ω} (g : Q.Ground Γ) {T : G.Tel Γ} (V : G.Valid T) (d : S.Request T) →
    Fields (O.lower-layout g T) Ω → Request Ω
  elaborate g {T} V d = select (O.lower-layout g T) (Q.lower g d) Own.permit-owned Own.callback-owned
    where module Own = O.Lower g V d using (permit-owned; callback-owned)

  compile : ∀ {Γ} (g : Q.Ground Γ) {T : G.Tel Γ} (V : G.Valid T) (d : S.Request T) →
    Request (fst (chart (O.lower-layout g T)))
  compile g {T} V d = elaborate g V d (snd (chart (O.lower-layout g T)))

  -- The generative source supplies Reply(q). Reflected calls additionally
  -- ask for Reply(gate x q). The policy is actual sealed code which takes
  -- the original warrant in a fresh lexical slot and pays the gate.
  module Call {Ω : R.Con} (x : R.Key Ω) (d : Request Ω) where
    q = key d
    w = warrant d
    inbox = Ω R.▻ R.reply q
    due = R.reply (R.gate x q)
    result : R.Ty inbox
    result = R.pull due R.drop
    Policy = R.Tm Ω (R.codeT inbox result)

    authorize : Policy → R.Tm Ω due
    authorize policy = N.cast (R.ty-id due) (N.cast (R.project-type due R.ident written)
      (R.splice policy (R.extend-sub R.ident written)))
      where written = R.inst w R.ident

    dispatch : Policy → N.Normal Ω x
    dispatch policy = N.ask q (authorize policy) (destination d) (N.give (callback d))

    program : Policy → R.Cmd Ω x (R.reply R.last)
    program policy = N.emit (dispatch policy)

    reindex : ∀ {Ψ} (policy : Policy) (σ : R.Sub Ψ Ω) →
      R.Cmd Ψ (R.at x σ) (R.reply R.last)
    reindex policy σ = N.emit (N.reindex (dispatch policy) σ)
