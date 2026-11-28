{-# OPTIONS --cubical --safe --guardedness #-}
module ClockProofWireEquivalence where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty.Base as Empty using (⊥)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Int.Properties using (·IdR; discreteℤ)
open import Cubical.Data.Maybe.Base using (just)
open import Cubical.HITs.S1.Base as C using (S¹; base; loop)
import ClockProofTransformer as P
import ClockProofWireMachine as M
import ClockProofWireRegraft as G

-- Testing both scripts at one turn is a complete extensional test of the
-- authored language. A passing result reconstructs pointwise paths even
-- when X itself is a path space and the incoming comparison is higher.
module Probe (f g : P.Program) where
  packet = M.compare-packet f (pos 1) g (pos 1)
  flag = G.whole (M.machine (M.encode packet))

  private
    code : (p : P.Program) → M.output p (pos 1) ≡ P.degree p
    code p = ·IdR (P.score p) ∙ sym (P.computes p)

  numbers = M.output f (pos 1) ≡ M.output g (pos 1)
  test = discreteℤ (M.output f (pos 1)) (M.output g (pos 1))
  reading : flag ≡ just (M.bit test)
  reading = cong G.whole (M.accepts packet)

  Agreement : (ℓ : Level) → Type (ℓ-suc ℓ)
  Agreement ℓ = (X : Type ℓ) (x : X) (h : x ≡ x) → P.run f h ≡ P.run g h

  replace : ∀ {ℓ} → numbers → Agreement ℓ
  replace e X x p = P.agree f g (sym (code f) ∙ e ∙ code g) p

  -- Each individual universe can see the same counterexample. Lifting
  -- the circle and lowering its observed result avoids a resizing axiom.
  measure : ∀ {ℓ} → Agreement ℓ → numbers
  measure {ℓ} all = code f ∙ cong C.winding (cong (cong lower)
    (P.natural up f loop ∙ all (Lift {j = ℓ} S¹) (up base) (cong up loop)
      ∙ sym (P.natural up g loop))) ∙ sym (code g)
    where
    up : S¹ → Lift {j = ℓ} S¹
    up = lift

  module At (ℓ : Level) = G.Gate test (replace {ℓ}) (measure {ℓ}) flag reading

  -- Failure has a particular source witness on the standard generator.
  counterexample : flag ≡ just 0 → P.run f loop ≡ P.run g loop → ⊥
  counterexample miss e = At.reject ℓ-zero miss (replace (code f ∙ cong C.winding e ∙ sym (code g)))

Pass : P.Program → P.Program → Type
Pass f g = Probe.flag f g ≡ just 1

-- Certified comparisons remain usable when the caller supplies another
-- proof editor as the argument or as the surrounding resident program.
compose : ∀ {f g u v} → Pass f g → Pass u v → Pass (P.feed f u) (P.feed g v)
compose {f} {g} {u} {v} a b = Probe.At.certify (P.feed f u) (P.feed g v) ℓ-zero λ X x h →
  P.feed-law f u h ∙ cong (P.run u) (Probe.At.recover f g ℓ-zero a X x h)
    ∙ Probe.At.recover u v ℓ-zero b X x (P.run g h) ∙ sym (P.feed-law g v h)

-- Independently authored operations need only supply naturality under all
-- maps of small types. Their implementations and naturality witnesses are
-- never serialized. The comparison of their compiled scripts suffices.
Operation = (X : Type) (x : X) → x ≡ x → x ≡ x

Natural : Operation → Type₁
Natural o = (X Y : Type) (k : X → Y) (x : X) (h : x ≡ x) →
  cong k (o X x h) ≡ o Y (k x) (cong k h)

module External (s t : Operation) (ls : Natural s) (lt : Natural t) where
  module S = P.External s ls
  module T = P.External t lt
  module Q = Probe S.compiled T.compiled

  Pointwise = (X : Type) (x : X) (h : x ≡ x) → s X x h ≡ t X x h

  implements : Q.numbers → Pointwise
  implements e X x h = sym (S.implements X x h) ∙ Q.replace e X x h ∙ T.implements X x h

  necessary : Pointwise → Q.numbers
  necessary same = Q.measure {ℓ-zero}
    (λ X x h → S.implements X x h ∙ same X x h ∙ sym (T.implements X x h))

  module Decision = G.Gate Q.test implements necessary Q.flag Q.reading
