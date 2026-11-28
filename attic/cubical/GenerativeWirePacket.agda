{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeWirePacket where

open import Cubical.Foundations.Prelude
import GenerativeWire as W
import GenerativeAnnotatedRequest as A
import GenerativeRequestSource as Source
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

module At {Γ} (T : G.Tel Γ) (valid : G.Valid T) (w : Packet) where
  record Opening : Type where
    constructor opened
    field
      operands : A.Operands Γ
      exact : emit operands ≡ w
      receipt : A.At.Receipt T valid operands

    request : Source.Request T
    request = A.At.Receipt.request T valid operands receipt
