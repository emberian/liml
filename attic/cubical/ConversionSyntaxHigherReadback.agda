{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherReadback where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit.Base using (tt*)
import ConversionSyntaxHigher

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module H = ConversionSyntaxHigher.Over Atom Edge
  module P = H.P
  module T = H.T
  module I = H.I
  module L = H.L

  -- Reify an entire staged result into the object language at any lexical
  -- scope. Request bodies and substitutions remain syntax at readback.
  read : ∀ {Ξ Γ x a} → P.Plan Γ x a → T.Term Ξ (H.Pg Γ x a)
  read (P.quoteᶜ c) = T.con (H.quoteᵒ c)
  read (P.answer v) = T.app (T.con H.answerᵒ) (T.con (H.proofᵒ v))
  read (P.choose b t f) = T.app (T.app (T.app (T.con H.chooseᵒ) (T.con (H.proofᵒ b))) (read t)) (read f)
  read (P.handoff tag q w r k) = T.app (T.app (T.con (H.handoffᵒ tag q r)) (T.con (H.proofᵒ w))) (read k)
  read (P.clock p k) = T.app (T.con (H.clockᵒ p)) (read k)
  read (P.sequence b s k) = T.app (T.app (T.con (H.sequenceᵒ b)) (read s)) (read k)
  read (P.splice σ s) = T.app (T.con (H.spliceᵒ σ)) (read s)

  reifies : ∀ {Ξ Γ x a} (s : P.Plan Γ x a) (ρ : I.Env H.Stage Ξ) → H.Staging.eval (read s) ρ ≡ s
  reifies (P.quoteᶜ c) ρ = refl
  reifies (P.answer v) ρ = refl
  reifies (P.choose b t f) ρ i = P.choose b (reifies t ρ i) (reifies f ρ i)
  reifies (P.handoff tag q w r k) ρ i = P.handoff tag q w r (reifies k ρ i)
  reifies (P.clock p k) ρ i = P.clock p (reifies k ρ i)
  reifies (P.sequence b s k) ρ i = P.sequence b (reifies s ρ i) (reifies k ρ i)
  reifies (P.splice σ s) ρ i = P.splice σ (reifies s ρ i)

  close : ∀ {Γ x a} → T.Term L.ε (H.Pg Γ x a) → T.Term L.ε (H.Pg Γ x a)
  close t = read (H.stage t)

  stage-close : ∀ {Γ x a} (t : T.Term L.ε (H.Pg Γ x a)) → H.stage (close t) ≡ H.stage t
  stage-close t = reifies (H.stage t) tt*

  close-twice : ∀ {Γ x a} (t : T.Term L.ε (H.Pg Γ x a)) → close (close t) ≡ close t
  close-twice t = cong read (stage-close t)

  -- Paths among plan values can be carried back to closed programs.
  -- Keep the exact chosen path by whiskering with the two section paths.
  module Between {Γ x a} (s t : P.Plan Γ x a) where
    S = H.stage {Γ} {x} {a}
    Q = read {L.ε} {Γ} {x} {a}
    carry : s ≡ t → Q s ≡ Q t
    carry = cong Q
    commute : (p : s ≡ t) → PathP (λ i → S (Q (p i)) ≡ p i) (reifies s tt*) (reifies t tt*)
    commute p i = reifies (p i) tt*
