{-# OPTIONS --cubical --safe --guardedness #-}
module EffectFiniteUnbounded where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Bool.Base using (Bool; false)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_<_; _≤_; zero-≤; suc-≤-suc; ¬-suc-n<n; pred-≤-pred; ¬-<-zero; isProp≤)
open import Cubical.Data.Empty as Empty using (⊥; isProp⊥)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
import EffectFiniteObservation as Finite
import ReflectedRelationBase
open import Cubical.Data.Sum.Base using (inl; inr)
import ResidentProtocol

module Lengths {w c r a} (S : ResidentProtocol.Signature w c r)
               (A : ResidentProtocol.Signature.World S → Type a) where
  module P = ResidentProtocol.Protocol S
  module Obs = Finite.For S A
  count : ∀ {x} (p : P.Program A x) → P.Play p → ℕ
  count (P.ret z) _ = zero
  count (P.call o k) (v , ρ) = suc (count (k v) ρ)

  within : ∀ n {x} (p : P.Program A x) → Obs.Bounds n p →
           (ρ : P.Play p) → count p ρ < n
  within zero _ ()
  within (suc n) (P.ret z) b ρ = suc-≤-suc zero-≤
  within (suc n) (P.call o k) b (v , ρ) = suc-≤-suc (within n (k v) (b v) ρ)

  module Approximate (fallback : (x : P.World) → A x) where
    clip : (n : ℕ) {x : P.World} → P.Program A x → P.Program A x
    clip zero {x} p = P.ret (fallback x)
    clip (suc n) (P.ret z) = P.ret z
    clip (suc n) (P.call o k) = P.call o (λ v → clip n (k v))

    fits : ∀ n {x} (p : P.Program A x) → Obs.Bounds (suc n) (clip n p)
    fits zero p = tt*
    fits (suc n) (P.ret z) = tt*
    fits (suc n) (P.call o k) v = fits n (k v)

    unchanged : ∀ n {x} (p : P.Program A x) → Obs.observe n (clip n p) ≡ Obs.observe n p
    unchanged zero p = refl
    unchanged (suc n) (P.ret z) = refl
    unchanged (suc n) (P.call o k) i = inr (o , λ v → unchanged n (k v) i)

module O = ReflectedRelationBase.Over Unit (λ _ _ → Unit)
module S = O.S

-- The caller already has a warrant for this service. Every request goes
-- to the same world and can return an arbitrary natural number.
counter : O.Ground ℓ-zero
counter = record { World = Unit ; Ticket = λ _ → ℕ ; policy = λ _ _ → tt
                 ; point = λ _ → tt ; edge = λ _ _ _ → refl }

module M = O.Sem counter
module P = M.P

Γ = S.empty S.▻ S.reply (S.gate (S.atom tt) (S.atom tt))
initial : M.Env Γ
initial = tt* , 0

start : S.Key Γ
start = S.atom tt
result : S.Ty (S.names Γ)
result = S.bool _
B : Unit → Type₀
B = λ x → M.El result (initial , x)

ask : P.Command tt
ask = tt , snd initial , (λ _ → tt)

-- All these branches terminate by recursion on the first actual reply.
delay : ℕ → P.Program B tt
delay zero = P.ret (lift false)
delay (suc n) = P.call ask (λ _ → delay n)

server : P.Program B tt
server = P.call ask delay

module L = Lengths M.signature B

receipt : (n : ℕ) → P.Play (delay n)
receipt zero = tt*
receipt (suc n) = 0 , receipt n

calls : (n : ℕ) → L.count (delay n) (receipt n) ≡ n
calls zero = refl
calls (suc n) = cong suc (calls n)

duration : (n : ℕ) → Σ[ ρ ∈ P.Play server ] L.count server ρ ≡ suc n
duration n = (n , receipt n) , cong suc (calls n)

private
  delay-value : (n : ℕ) (ρ : P.Play (delay n)) → P.value (delay n) ρ ≡ lift false
  delay-value zero _ = refl
  delay-value (suc n) (_ , ρ) = delay-value n ρ

constant-value : (ρ : P.Play server) → P.value server ρ ≡ lift false
constant-value (n , ρ) = delay-value n ρ


-- A productive finite run for every branch does not give a uniform depth.
-- This remains detectable when the observer throws away *everything*
-- except the number of calls in a complete receipt.
ReplaysLengths : P.Program B tt → Type₀
ReplaysLengths p = (ρ : P.Play server) → Σ[ τ ∈ P.Play p ] L.count p τ ≡ L.count server ρ

bounded-cannot-replay : ∀ n (p : P.Program B tt) → L.Obs.Bounds n p → ReplaysLengths p → ⊥
bounded-cannot-replay n p b replay = ¬-suc-n<n (subst (_< n) (snd used ∙ snd (duration n))
                                                        (L.within n p b (fst used)))
  where used = replay (fst (duration n))

no-bound : ∀ n → L.Obs.Bounds n server → ⊥
no-bound n b = bounded-cannot-replay n server b (λ ρ → ρ , refl)

module Approx = L.Approximate (λ _ → lift false)

-- Every finite prefix has a uniformly bounded representative, even
-- though taking the whole compatible sequence leaves the bounded image.
approximants : (n : ℕ) → Σ[ p ∈ P.Program B tt ]
  Σ[ b ∈ L.Obs.Bounds (suc n) p ] L.Obs.observe n p ≡ L.Obs.observe n server
approximants n = Approx.clip n server , Approx.fits n server , Approx.unchanged n server

module Source = Finite.Source Unit (λ _ _ → Unit) ℓ-zero

source-cannot-replay : (c : S.Cmd Γ start result) → ReplaysLengths (M.execute c initial) → ⊥
source-cannot-replay c rp = PT.rec isProp⊥
  (λ { (n , all) → bounded-cannot-replay n (M.execute c initial) (all counter initial) rp })
  (Source.bounded c)

not-denotable : (c : S.Cmd Γ start result) → M.execute c initial ≡ server → ⊥
not-denotable c path = source-cannot-replay c (subst ReplaysLengths (sym path) (λ ρ → ρ , refl))


-- How much future work may a reply select? For an arbitrary workload
-- f, the first request and the eventual return account for two levels.
-- The remaining budget must dominate f on the *entire* reply fiber.
workload : (ℕ → ℕ) → P.Program B tt
workload f = P.call ask (λ v → delay (f v))

private
  fits-delay : ∀ h n → n ≤ h → L.Obs.Bounds (suc h) (delay n)
  fits-delay h zero _ = tt*
  fits-delay zero (suc n) cap = Empty.rec (¬-<-zero cap)
  fits-delay (suc h) (suc n) cap _ = fits-delay h n (pred-≤-pred cap)

exact-budget : (h : ℕ) (f : ℕ → ℕ) →
    L.Obs.Bounds (suc (suc h)) (workload f) ≃ ((v : ℕ) → f v ≤ h)
exact-budget h f = propBiimpl→Equiv
  (L.Obs.total-prop (suc (suc h)) (L.Obs.observe (suc (suc h)) (workload f)))
  (isPropΠ (λ _ → isProp≤)) extract (λ cap v → fits-delay h (f v) (cap v))
  where
  extract : L.Obs.Bounds (suc (suc h)) (workload f) → (v : ℕ) → f v ≤ h
  extract bound v = pred-≤-pred (subst (_< suc h) (calls (f v))
      (L.within (suc h) (delay (f v)) (bound v) (receipt (f v))))

-- Testing every bounded candidate at an appropriate finite depth exposes
-- a disagreement. The quotient of source commands gives the depth merely.
separating-horizon : (c : S.Cmd Γ start result) → ∥ Σ[ n ∈ ℕ ]
    (L.Obs.observe n (M.execute c initial) ≡ L.Obs.observe n server → ⊥) ∥₁
separating-horizon c = PT.map (λ { (n , all) → n , (λ h → not-denotable c
  (L.Obs.reflects n (M.execute c initial) server (all counter initial) h)) }) (Source.bounded c)
