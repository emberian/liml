{-# OPTIONS --cubical --safe --guardedness #-}
module EffectFiniteIterationExample where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Empty using (⊥; isProp⊥)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Data.Bool.Base using (false)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
import EffectFiniteUnbounded as V
import EffectFiniteIteration as E

open V using (counter; Γ; initial; result; server; delay; workload)
module S = V.S
module M = V.M
module P = V.P

origin : S.Key S.empty
origin = S.atom tt
here : S.Key Γ
here = S.at origin S.drop
Δ = Γ S.▻ S.reply here
route : S.Key Δ
route = S.at here S.drop

-- Reindex an archived warrant together with the two keys that name its
-- caller and callee. Its value remains the stored value at every cut.
module Permit {Ξ : S.Con} (q : S.Key Ξ) {Ω : S.Con} (σ : S.Sub Ω Ξ)
              (u : S.Tm Ω (S.pull (S.reply (S.gate q q)) σ)) where
  private
    p = S.reply-pull (S.gate q q) σ
    t = subst (S.Tm Ω) p u
    h = cong S.reply (S.gate-pull q q σ)
  abstract
    grant : S.Tm Ω (S.reply (S.gate (S.at q σ) (S.at q σ)))
    grant = subst (S.Tm Ω) h t

    read : (γ : M.Env Ω) → M.val grant γ ≡ M.val u γ
    read γ = sym ((λ i → M.val (subst-filler (S.Tm Ω) p u i) γ) ∙
                  (λ i → M.val (subst-filler (S.Tm Ω) h t i) γ))

module Outer = Permit origin {Ω = Γ} S.drop S.var
module Inner = Permit here {Ω = Δ} S.drop (S.inst Outer.grant S.drop)

return-false : S.Cmd Δ route (S.pull result (S.lift-name S.drop))
return-false = S.done (S.inst (S.inst (S.bit false) (S.lift-name S.drop)) (S.plug route))

module Lang = E.Source Unit (λ _ _ → Unit) Unit (λ _ → tt)

image : Lang.Code Γ here result 0
image = Lang.measure tt (Lang.reindex Lang.named S.drop) Outer.grant route
    (Lang.before (Lang.repeat E.last (Lang.emit route Inner.grant)) (Lang.embedded return-false))

module Inst (decode : ℕ → ℕ) where
  module I = Lang.Interpret counter (λ _ → decode) using (execute; Run; adequacy; module C)
  module C = I.C using (lower; times; send; done)

  resident : P.Program V.B tt
  resident = I.execute image initial E.blank

  private
    loop : ℕ → ℕ → P.Program V.B tt
    loop n grant = C.lower (C.times n (C.send tt grant (λ _ → C.done))) (P.ret (lift false))

    from-zero : (n : ℕ) → loop n 0 ≡ delay n
    from-zero zero = refl
    from-zero (suc n) i = P.call V.ask (λ _ → from-zero n i)

    body : (v : ℕ) → loop (decode v) (M.val Inner.grant (initial , v)) ≡ delay (decode v)
    body v = cong (loop (decode v)) (Inner.read (initial , v) ∙ Outer.read initial) ∙
             from-zero (decode v)

  -- Every command, its actual warrant and all the continuations agree.
  -- Changing the readout changes precisely how much work follows v.
  exact : resident ≡ workload decode
  exact i = P.call (tt , Outer.read initial i , (λ _ → tt)) (λ v → body v i)

  receipts : I.Run image initial E.blank ≃ P.Play (workload decode)
  receipts = I.adequacy image initial E.blank ∙ₑ pathToEquiv (cong P.Play exact)

  private
    loop-count : (n grant : ℕ) (ρ : P.Play (loop n grant)) → V.L.count (loop n grant) ρ ≡ n
    loop-count zero grant _ = refl
    loop-count (suc n) grant (_ , ρ) = cong suc (loop-count n grant ρ)

  calls : (ρ : P.Play resident) → V.L.count resident ρ ≡ suc (decode (fst ρ))
  calls (v , tail) = cong suc (loop-count (decode v) (M.val Inner.grant (initial , v)) tail)

  exact-budget : (h : ℕ) → V.L.Obs.Bounds (suc (suc h)) resident ≃ ((v : ℕ) → decode v ≤ h)
  exact-budget h = pathToEquiv (cong (V.L.Obs.Bounds (suc (suc h))) exact) ∙ₑ V.exact-budget h decode

-- Identity readout realizes the previous semantic counterexample with a
-- single authorized source resident, at the same cut and supplied warrant.
module Id = Inst (λ v → v) using (resident; exact)

realizes-server : Id.resident ≡ server
realizes-server = Id.exact

strict-extension : (c : S.Cmd Γ here result) → M.execute c initial ≡ Id.resident → ⊥
strict-extension c eq = PT.rec isProp⊥
  (λ { (n , all) → V.no-bound n (subst (V.L.Obs.Bounds n) (eq ∙ realizes-server) (all counter initial)) })
  (V.Source.bounded c)

-- Erasing the observation at the port executes the very same source
-- with a uniform two-level observation depth.
module Erased = Inst (λ _ → 0) using (resident)

erased-bound : V.L.Obs.Bounds 2 Erased.resident
erased-bound _ = tt*
