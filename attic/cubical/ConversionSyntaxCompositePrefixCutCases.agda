{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxCompositePrefixCutCases where

open import Cubical.Foundations.Prelude
import ResidentProtocol as RP
import RelationalPlay
import ConversionSyntaxCompositeBridge as Composite

module Chain {w₀ c₀ r₀ w₁ c₁ r₁ w₂ c₂ r₂ e f}
  (S : RP.Signature w₀ c₀ r₀) (T : RP.Signature w₁ c₁ r₁) (U : RP.Signature w₂ c₂ r₂)
  (B : RelationalPlay.Between.Bridge S T e) (C : RelationalPlay.Between.Bridge T U f) where
  private
    module BC = RelationalPlay.Between.Bridge B using (WorldR; CommandR)
    module CD = RelationalPlay.Between.Bridge C using (WorldR; CommandR)
  module Results {a d k b c} {A : RP.Signature.World S → Type a} {D : RP.Signature.World T → Type d}
    {E : RP.Signature.World U → Type k} (V01 : ∀ {x y} → BC.WorldR x y → A x → D y → Type b)
    (V12 : ∀ {y z} → CD.WorldR y z → D y → E z → Type c) where
    private
      module R01 = RelationalPlay.Between.Lifted S T B {A = A} {D = D} V01 using (ProgramR; retR; callR)
      module R12 = RelationalPlay.Between.Lifted T U C {A = D} {D = E} V12 using (ProgramR; retR; callR)
      open Composite.Chain.Results S T U B C {A = A} {D = D} {E = E} V01 V12 using (view; ret-view; call-view)

    -- Abstract the motive once. Each consumer may inspect both complete
    -- derivations while sharing the same middle command and its replies.
    module For {v} (P : ∀ {x y z s t p q r} (g : R01.ProgramR {x} {y} s p q)
                        (h : R12.ProgramR {y} {z} t q r) → Type v) where
      cases :
        (∀ {x y z s t a b c} (l : V01 {x} {y} s a b) (r : V12 {y} {z} t b c) →
           P (R01.retR l) (R12.retR r)) →
        (∀ {x y z s t o u w p q r} (l : BC.CommandR {x} {y} s o u) (i : CD.CommandR {y} {z} t u w)
           g h → P (R01.callR {k = p} {h = q} l g) (R12.callR {k = q} {h = r} i h)) →
        ∀ {x y z s t p q r} (g : R01.ProgramR {x} {y} s p q) (h : R12.ProgramR {y} {z} t q r) → P g h
      cases ret call (R01.retR l) h with view h
      ... | ret-view r = ret l r
      cases ret call (R01.callR l g) h with view h
      ... | call-view i k = call l i g k
