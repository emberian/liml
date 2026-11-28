{-# OPTIONS --cubical --safe --guardedness #-}
module ScopedClientProbe where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base using (inr)
import ResidentProtocol as RP
import ScopedOperation as Op
import ScopedOperationSource as Written

module Test {ℓ} (S : RP.Signature ℓ ℓ ℓ) (o : Op.Operation (RP.Signature.World S)) where
  module L = Op.One S o
  module D = Op.Operation o
  module P = L.P

  -- Independently written at a declaration, this client cannot inspect
  -- the method body. It saves all three outputs, including the actual
  -- clock and law. At the declared successor it must pull the whole result
  -- *back* along the supplied path, so the binder can move it forward.
  probe : ∀ w (a : D.Arg w) → Written.Source (Op.Extend S o) (Op.atEnd o w a) w
  probe w a = Written.ask (inr a) λ { (z , rr) →
    Written.pure (subst (Op.atEnd o w a) (sym (fst (snd rr))) rr) }

  private
    return-along : (B : P.World → Type ℓ) {x y : P.World} (p : x ≡ y) (u : B y) →
      P.move p (P.ret (subst B (sym p) u)) ≡ P.ret u
    return-along B {x} p = J (λ y p → (u : B y) → P.move p (P.ret (subst B (sym p) u)) ≡ P.ret u)
      (λ u → substRefl {B = P.Program B} _ ∙ cong P.ret (substRefl {B = B} u)) p

  call-returns-method : (m : L.Method) (w : P.World) (a : D.Arg w) →
    L.close m (Written.compile (probe w a)) ≡ m w a
  call-returns-method m w a = cong (P.bind (m w a)) (funExt λ z → funExt λ rr →
    return-along (Op.atEnd o w a) (fst (snd rr)) rr) ∙ P.bind-unit (m w a)

  -- Relate entire base programs, which allows any further observer and
  -- records intermediate base effects. A screen-only equality would be
  -- weaker. The tests range over the source language including nested
  -- declarations and response-dependent continuations.
  All : L.Method → L.Method → Type (ℓ-suc ℓ)
  All m n = (B : P.World → Type ℓ) (w : P.World) (c : Written.Source (Op.Extend S o) B w) →
    L.close m (Written.compile c) ≡ L.close n (Written.compile c)

  Probes : L.Method → L.Method → Type ℓ
  Probes m n = (w : P.World) (a : D.Arg w) →
    L.close m (Written.compile (probe w a)) ≡ L.close n (Written.compile (probe w a))

  restrict : ∀ {m n} → All m n → Probes m n
  restrict all w a = all _ w (probe w a)

  identifies : ∀ {m n} → Probes m n → m ≡ n
  identifies {m} {n} agree = funExt λ w → funExt λ a →
    sym (call-returns-method m w a) ∙ agree w a ∙ call-returns-method n w a

  clients : ∀ {m n} → m ≡ n → All m n
  clients path B w c = cong (λ d → L.close d (Written.compile c)) path

  probes-suffice : ∀ {m n} → Probes m n → All m n
  probes-suffice checks = clients (identifies checks)
