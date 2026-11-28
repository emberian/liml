{-# OPTIONS --cubical --safe --guardedness #-}
module ProductiveClockHandler where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
import ResidentProtocol as RP
import ResidentHandler as RH
import PersistentImage
import ProductiveRefoliation

-- Install the finite method for the very clock whose infinite history
-- is classified by Timed.observations. The method records the requests
-- it made while deciding its boundary. Its return justifies the cut at
-- which the next method can run.
module Install {s r c} (S : Type s) (R : S → Type r) (N : (x : S) → R x → S)
               (Clock : S → Type c) where
  module C = ProductiveRefoliation.ProgramClock S R N Clock
  module P = C.P
  module G = C.G

  read : ∀ {a x} {A : S → Type a} (p : P.Program A x) → G.Session x → P.Play p
  read (P.ret a) s = tt*
  read (P.call _ f) s = G.Session.receipt s , read (f (G.Session.receipt s)) (G.Session.later s)

  output : ∀ {a x} {A : S → Type a} (p : P.Program A x) → G.Session x → Σ S A
  output p s = P.end p (read p s) , P.value p (read p s)

  listen : ∀ {b x} {B : S → Type b} (p : P.Program Clock x) →
           ((ρ : P.Play p) → P.Program B (P.end p ρ)) → P.Program B x
  listen (P.ret c) k = k tt*
  listen (P.call _ f) k = P.call tt (λ a → listen (f a) (λ ρ → k (a , ρ)))

  result : ∀ {b x} {B : S → Type b} (p : P.Program Clock x)
    (k : (ρ : P.Play p) → P.Program B (P.end p ρ)) (s : G.Session x) →
    output (listen p k) s ≡ output (k (C.observe p s)) (C.suffix p s)
  result (P.ret c) k s = refl
  result (P.call _ f) k s =
    result (f (G.Session.receipt s)) (λ ρ → k (G.Session.receipt s , ρ)) (G.Session.later s)

  module By (decide : (x : S) → Clock x → (a : R x) → P.Program Clock (N x a)) where
    module B = C.By decide

    chart : RP.Signature (ℓ-max s c) ℓ-zero r
    RP.Signature.World chart = B.Position
    RP.Signature.Command chart _ = Unit
    RP.Signature.Answer chart z _ = B.Block z
    RP.Signature.next chart z _ = B.move z

    module H = RH.Between chart C.source
    Evidence : B.Position → S → Type s
    Evidence z x = fst z ≡ x

    clock-handler : H.Handler s
    H.Handler.State clock-handler = Evidence
    H.Handler.interpret clock-handler {z} h _ =
      subst (P.Program (λ y → Σ[ ρ ∈ B.Block z ] Evidence (B.move z ρ) y)) h
        (listen (B.turn z) (λ ρ → P.ret (ρ , refl)))

    method : (z : B.Position) → P.Program (H.Handler.Response clock-handler z tt) (fst z)
    method z = H.Handler.interpret clock-handler {z} refl tt

    -- The actual method run on the source session returns the exact block
    -- seen in its infinite regrouping, at its reconstructed cut. This also
    -- compares the returned cut evidence, which may have higher paths.
    handoff : (z : B.Position) (s : G.Session (fst z)) →
      output (method z) s ≡
        (fst (B.move z (B.B.Session.receipt (B.group (snd z) s))) ,
         B.B.Session.receipt (B.group (snd z) s) , refl)
    handoff z s = cong (λ p → output p s)
      (substRefl {B = P.Program (H.Handler.Response clock-handler z tt)}
        (listen (B.turn z) (λ ρ → P.ret (ρ , refl))))
      ∙ result (B.turn z) (λ ρ → P.ret (ρ , refl)) s

-- In a living source image the graph nodes retain both the lexical
-- environment and residual telescope. Clock code here observes real turn
-- receipts of that program, evaluated in the actual lexical environment.
module Live {ℓ c} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  module L = PersistentImage.Persistent X F gate
  module With (Clock : L.Cursor → Type c) where
    module Instrument = Install L.Cursor
      (λ z → L.Receipt (L.Cursor.source z) (L.Cursor.environment z)) L.nextCursor Clock
