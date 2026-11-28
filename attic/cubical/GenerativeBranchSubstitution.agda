{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeBranchSubstitution where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Unit.Base using (tt*)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as Z
import GenerativeObservationSource as O
import GenerativeObservationSequence as Q
import GenerativeObservationTransport
import GenerativeWarrantStructural
import GenerativeLiftWarrants
import GenerativeObservationDispatch
import GenerativeSequenceRun

-- The same resident can run in two different lexical worlds after an
-- authored substitution. In addition to the erased arity map we retain
-- the actual tracking paths of every paid slot under that substitution.
module Model {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module S = GenerativeSequenceRun.Model Addr K T Answers using (Environment; supply)
  module M = GenerativeObservationDispatch.Model Addr K T Answers using (module W; module D; Paid; value)
  private module Term = GenerativeObservationTransport.Model Addr K T Answers using (module At)
  private module Binder = GenerativeLiftWarrants.Model K T Answers using (sub-paid; under-sub-paid)
  private module Law = GenerativeWarrantStructural.Model K T Answers using (weakenW)
  open M using (module D; module W)
  private module El = W.B using (El; sub-family; under-sub; EnvLine)

  record Tracks {Γ Δ} (s : G.Tel Γ) (u : G.Tel Δ) (σ : L.Sub Γ Δ) (fit : Z.SubFit s u σ)
      (receiver : S.Environment u) (captured : S.Environment s) : Type ℓ where
    constructor track
    field
      env : El.EnvLine (D.subEnv σ (fst receiver)) (fst captured)
      slots : Binder.sub-paid {s = s} {u = u} σ fit {fst receiver} (snd receiver) {fst captured} (snd captured) env

  extend : ∀ {Γ a} (s : G.Tel Γ) (A : G.Ty Γ a) (e : S.Environment s) (x : D.Val a) →
    El.El A (fst e) x → S.Environment (G.snoc s A)
  extend s A (ρ , η) x h = D.extend ρ x , W.extendW {s = s} {A = A} {ρ = ρ} {x = x} η h

  under : ∀ {Γ Δ a} {s : G.Tel Γ} {u : G.Tel Δ} (σ : L.Sub Γ Δ) (fit : Z.SubFit s u σ)
    {receiver : S.Environment u} {captured : S.Environment s} (m : Tracks s u σ fit receiver captured)
    (A : G.Ty Γ a) (x : D.Val a) {h₀ : El.El (G.subTy σ A) (fst receiver) x} {h₁ : El.El A (fst captured) x} →
    PathP (λ i → El.sub-family σ A (fst receiver) (fst captured) (Tracks.env m) x i) h₀ h₁ →
    Tracks (G.snoc s A) (G.snoc u (G.subTy σ A)) (L.liftS σ) (Z.liftSub {T = s} {U = u} {A = A} fit)
      (extend u (G.subTy σ A) receiver x h₀) (extend s A captured x h₁)
  under {s = s} {u} σ fit {receiver = δ , ν} {γ , ξ} (track q slots) A x {h₀} {h₁} paid =
    track (El.under-sub σ δ γ q x)
      (Binder.under-sub-paid {s = s} {u = u} Law.weakenW σ fit {δ} ν {γ} ξ q slots {A = A} x {h₀} {h₁} paid)

  operand : ∀ {Γ Δ} {s : G.Tel Γ} {u : G.Tel Δ} (σ : L.Sub Γ Δ) (fit : Z.SubFit s u σ)
    {receiver : S.Environment u} {captured : S.Environment s} → Tracks s u σ fit receiver captured →
    (p : O.Operand s) → M.value (O.Substitution.operand σ fit p) (fst receiver) (snd receiver) ≡
                         M.value p (fst captured) (snd captured)
  operand {s = s} {u} σ fit {δ , ν} {γ , ξ} (track q paid) =
    Term.At.operand {s = s} {t = u} σ fit δ ν γ ξ q paid

  -- The address of a branch return is an additional lexical slot. Its
  -- just-returned warrant inhabits a family indexed by that specific
  -- address. Extend the original tracks twice to cover both binders.
  output : ∀ {Γ Δ} {s : G.Tel Γ} {u : G.Tel Δ} (σ : L.Sub Γ Δ) (fit : Z.SubFit s u σ)
    {receiver : S.Environment u} {captured : S.Environment s} (m : Tracks s u σ fit receiver captured) →
    (d : M.Paid) → Tracks (Q.output s) (Q.output u) (L.liftS (L.liftS σ)) (Q.output-fit {s = s} {t = u} {σ = σ} fit)
      (S.supply u receiver d) (S.supply s captured d)
  output {s = s} {u} σ fit {δ , ν} {γ , ξ} m (k , t , h) =
    under {s = G.snoc s G.name} {u = G.snoc u G.name} (L.liftS σ) nfit named (G.reply (L.var L.vz)) t bound
    where
    nfit = Z.liftSub {T = s} {U = u} {θ = σ} {A = G.name} fit
    named = under {s = s} {u = u} σ fit m G.name k {h₀ = tt*} {h₁ = tt*} refl
    bound : PathP (λ i → Answers ((refl {x = k} ∙ refl) i) t) h h
    bound = subst (λ g → PathP (λ i → Answers (g i) t) h h) (rUnit (refl {x = k})) refl
