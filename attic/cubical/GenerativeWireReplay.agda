{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeWireReplay where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_; equivΠCod)
open import Cubical.Foundations.Univalence using (pathToEquiv)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeAnnotation as N
import GenerativeAnnotatedMap as M
import GenerativeWireShipment as Wire
import GenerativeWireDispatch

-- A term's value and its family can both move under a scope substitution.
-- Expressing the diagonal warrant in the old family at the new value is
-- precisely what the semantic substitution in DependentInterface does.
private
  reindex : ∀ {ℓ ℓ′} {X : Type ℓ} {A B : X → Type ℓ′} (F : (x : X) → A x ≡ B x)
    {x y : X} (p : x ≡ y) (h : A x) (k : B y) →
    PathP (λ i → F (p i) i) h k ≃ PathP (λ i → F x i) h (subst B (sym p) k)
  reindex {B = B} F {x} p h = J
    (λ y q → (k : B y) → PathP (λ i → F (q i) i) h k ≃ PathP (λ i → F x i) h (subst B (sym q) k))
    (λ k → pathToEquiv (cong (λ end → PathP (λ i → F x i) h end) (sym (substRefl {B = B} k)))) p

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  module Engine = GenerativeWireDispatch.Model Key Ticket Answers using (module At; module B; module W; module D; module I)
  module B = Engine.B
  module W = Engine.W
  module D = Engine.D
  module I = Engine.I

  module At {Γ Δ a} (c : Wire.Code Γ Δ a) (h : M.Accepted (Wire.shipment c)) where
    module E = Engine.At c
    module Loaded = E.Loaded h
    T = E.S
    U = E.U
    A = N.inferred T (Wire.Code.program c)
    t = N.term (Wire.Code.program c)
    σ : L.Sub Γ Δ
    σ = E.σ
    fit = M.formMap (Wire.Code.operands c) Loaded.V Loaded.X Loaded.paid
    typed = M.install (Wire.shipment c) h

    -- Both the program and the family are exactly the syntactic regraft
    -- rebuilt from fresh wire receipts, interpreted at a live target store.
    source-family : I.Family E.Ψ a
    source-family = B.family E.Ψ (G.subTy σ A)

    source-result : I.Typed {Ω = E.Ψ} source-family
    source-result = L.substT σ t , (λ { (δ , η) → W.evalW typed δ η })

    families : source-family ≡ I.pull Loaded.route E.family
    families i (δ , η) x = B.sub-family σ A δ (D.subEnv σ δ) (λ _ → refl) x i

    paid-slot : (w : I.World E.Ψ) {b : L.Ty} (v : L.Var Γ b) →
      PathP (λ i → B.sub-family σ (G.lookup T v) (fst w) (D.subEnv σ (fst w)) (λ _ → refl)
        (D.eval (σ v) (fst w)) i)
        (W.evalW (fit v) (fst w) (snd w)) (snd (I.on Loaded.route w) v)
    paid-slot (δ , η) v = transport-filler
      (B.sub-family σ (G.lookup T v) δ (D.subEnv σ δ) (λ _ → refl) (D.eval (σ v) δ))
      (W.evalW (fit v) δ η)

    PaidRun : Type ℓ
    PaidRun = (w : I.World E.Ψ) →
      PathP (λ i → families i w (I.value-sub Loaded.route t w i))
        (snd source-result w) (snd Loaded.local (I.on Loaded.route w))

    Replayed : Type ℓ
    Replayed = (w : I.World E.Ψ) → PathP
      (λ i → families i w (D.eval (L.substT σ t) (I.env E.Ψ w)))
      (snd source-result w) (snd Loaded.replay w)

    -- Each certificate connects the same two warrants viewed at different
    -- edges of the square. The equivalence keeps all paths of certificates.
    exact : PaidRun ≃ Replayed
    exact = equivΠCod (λ w → reindex (λ x j → families j w x) (I.value-sub Loaded.route t w)
      (snd source-result w) (snd Loaded.local (I.on Loaded.route w)))

    replay : PaidRun → PathP (λ i → I.Typed {Ω = E.Ψ} (families i)) source-result Loaded.replay
    replay paid i = L.substT σ t , λ w → fst exact paid w i
