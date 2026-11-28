{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeWireRequest where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty.Base using (⊥; rec)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import PureLambdaSyntax as L
import GenerativeWire as W
import GenerativeAnnotation as N
import GenerativeAnnotatedRequest as A
import GenerativeRequestGate as Gate
import GenerativeRequestSource as Source
import GenerativeRequestQuotation as Q
import GenerativeTelescope as G

-- The packet may name missing slots, use a term at the wrong arity,
-- or carry a well-scoped warrant for a sibling request.
record Packet : Type where
  constructor frame
  field key permit destination callback : W.RawTerm

emit : ∀ {Γ} → A.Operands Γ → Packet
emit f = frame (W.emitE key) (W.emitE permit) (W.emitE destination) (W.emitE callback)
  where open A.Operands f

unique : ∀ {Γ} {x y : A.Operands Γ} → emit x ≡ emit y → x ≡ y
unique p i = A.frame (W.uniqueE (cong Packet.key p) i) (W.uniqueE (cong Packet.permit p) i)
  (W.uniqueE (cong Packet.destination p) i) (W.uniqueE (cong Packet.callback p) i)

data Field : Type where key permit destination callback : Field

module Parser (Γ : L.Ctx) (w : Packet) where
  Parsed = Σ (A.Operands Γ) (λ x → emit x ≡ w)

  data Result : Type where
    parsed : (x : A.Operands Γ) → emit x ≡ w → Result
    malformed : Field → (Parsed → ⊥) → Result

  read : Result
  read with W.decodeE Γ L.key (Packet.key w)
  ... | no bad = malformed key (λ { (t , p) → bad (A.Operands.key t , cong Packet.key p) })
  ... | yes (k , kp) with W.decodeE Γ L.ticket (Packet.permit w)
  ...   | no bad = malformed permit (λ { (t , p) → bad (A.Operands.permit t , cong Packet.permit p) })
  ...   | yes (v , vp) with W.decodeE (Γ L.▻ L.ticket) L.key (Packet.destination w)
  ...     | no bad = malformed destination (λ { (t , p) →
    bad (A.Operands.destination t , cong Packet.destination p) })
  ...     | yes (d , dp) with W.decodeE (Γ L.▻ L.ticket) L.ticket (Packet.callback w)
  ...       | no bad = malformed callback (λ { (t , p) → bad (A.Operands.callback t , cong Packet.callback p) })
  ...       | yes (c , cp) = parsed (A.frame k v d c) (λ i → frame (kp i) (vp i) (dp i) (cp i))

module At {Γ} (T : G.Tel Γ) (valid : G.Valid T) (w : Packet) where
  module P = Parser Γ w

  record Opening : Type where
    constructor opened
    field
      operands : A.Operands Γ
      exact : emit operands ≡ w
      receipt : A.At.Receipt T valid operands

    request : Source.Request T
    request = A.At.Receipt.request T valid operands receipt

  data Decision : Type where
    accepted : Opening → Decision
    bad-syntax : Field → (P.Parsed → ⊥) → Decision
    bad-license : (d : A.Operands Γ) → emit d ≡ w → A.At.Refusal T valid d → Decision

  private
    refuse : (d : A.Operands Γ) (p : emit d ≡ w) → A.At.Refusal T valid d → Opening → ⊥
    refuse d p r (opened d′ q auth) =
      A.At.refutes T valid d r
        (subst (A.At.Receipt T valid) (unique (q ∙ sym p)) auth)

  decide : Decision
  decide with P.read
  ... | P.malformed f bad = bad-syntax f bad
  ... | P.parsed d p with A.At.receive T valid d
  ...   | A.At.accept r = accepted (opened d p r)
  ...   | A.At.refuse r = bad-license d p r

  result : Decision → Dec Opening
  result (accepted o) = yes o
  result (bad-syntax _ bad) = no (λ o → bad (Opening.operands o , Opening.exact o))
  result (bad-license d p r) = no (refuse d p r)

  opening : Dec Opening
  opening = result decide

  data Stage : Type where
    malformed : Field → Stage
    licensed : Gate.Status → Stage

  status : Decision → Stage
  status (accepted _) = licensed Gate.ready
  status (bad-syntax f _) = malformed f
  status (bad-license d _ r) = licensed (A.At.grade T valid d (A.At.refuse {T = T} {valid = valid} {d = d} r))

  ready : (d : Decision) → Opening → status d ≡ licensed Gate.ready
  ready (accepted _) o = refl
  ready (bad-syntax f bad) o = rec (bad (Opening.operands o , Opening.exact o))
  ready (bad-license d p r) o = rec (refuse d p r o)

-- The whole path starts from the written request before key reduction.
-- Its four original operands are preserved for any locally chosen receipt.
module Sender {Γ} {T : G.Tel Γ} (valid : G.Valid T) (source : Source.Request T) where
  module S = Q.Sender valid source
  packet = emit S.wire
  module R = At T valid packet

  admits : R.Opening
  admits = R.opened S.wire refl S.licensed

  reopens : R.status R.decide ≡ R.licensed Gate.ready
  reopens = R.ready R.decide admits

  module Returned (o : R.Opening) where
    private
      p = unique {x = R.Opening.operands o} {y = S.wire} (R.Opening.exact o)
      module O = Source.Request (R.Opening.request o)
      module I = Source.Request source

    key-returned : O.key ≡ I.key
    key-returned = cong (λ x → N.term (A.Operands.key x)) p ∙ S.K.erases

    permit-returned : O.permit ≡ I.permit
    permit-returned = cong (λ x → N.term (A.Operands.permit x)) p ∙ S.W.erases

    destination-returned : O.destination ≡ I.destination
    destination-returned = cong (λ x → N.term (A.Operands.destination x)) p ∙ S.D.erases

    callback-returned : O.callback ≡ I.callback
    callback-returned = cong (λ x → N.term (A.Operands.callback x)) p ∙ S.C.erases
