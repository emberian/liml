{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRequestSubstitution where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaNormal as L
import PureLambdaStructure as S
import PureLambdaSoundness as P
import PureLambdaEquations as E
import PureLambdaStability as K
import PureLambdaSubstitutions as N
open import GenerativeTelescope
import GenerativeTelescopeSubstitution as T
import GenerativeNormalSubstitution as M
import GenerativeRequestSource as Source
import GenerativeRequestReceiver as Receiver
open Receiver using (Operands; frame; ready; status)
module At = Receiver.At

private variable
  Γ Δ Θ : L.Ctx
  a : L.Ty

-- A checked environment provides the receiving programs for every
-- variable mentioned in all four operands. The incoming reply remains
-- free in the callback and is supplied only when execution resumes.
substitute : {T : Tel Γ} {U : Tel Δ} (σ : L.Sub Γ Δ) →
  T.SubFit T U σ → Source.Request T → Source.Request U
substitute {T = t} {U = u} σ h r =
  Source.ask (L.substT σ key) (L.substT σ permit)
    (T.substituteHas h key-typed) (T.substituteHas h permit-typed)
    (L.substT (L.liftS σ) destination) (L.substT (L.liftS σ) callback)
    (T.substituteHas lifted destination-typed) (T.substituteHas lifted callback-typed)
  where
  open Source.Request r
  lifted : T.SubFit receiving (snoc u (reply (L.substT σ key))) (L.liftS σ)
  lifted = T.liftSub {T = t} {U = u} {A = reply key} h

private
  run : L.Sub Γ Δ → L.Nf Γ a → L.Nf Δ a
  run σ n = L.nf (L.substT σ (L.embed n))

wire : L.Sub Γ Δ → Operands Γ → Operands Δ
wire σ (frame k w d c) = frame (run σ k) (run σ w) (run (L.liftS σ) d) (run (L.liftS σ) c)

move : {T : Tel Γ} {U : Tel Δ} → M.Map T U → Operands Γ → Operands Δ
move f = wire (N.writeSub (M.code f))

-- A sender may use a different expression for the transported key and
-- the destination may depend on the incoming reply. The receiver checks
-- the *moved* permit and callback in these two newly computed families.
module Reopen {T : Tel Γ} {U : Tel Δ} (w : Valid U) (f : M.Map T U)
              (d : Operands Γ) (r : At.Receipt T d) where
  module Before = At T d
  source = substitute (N.writeSub (M.code f)) (M.checks f) (Before.Receipt.request r)
  module After = Receiver.Archive w source
  receipt : At.Receipt U (move f d)
  receipt = After.archived
  admitted : status (At.receive U (move f d) w) ≡ ready
  admitted = After.reopens

private
  _∙S_ : L.Sub Γ Δ → L.Sub Δ Θ → L.Sub Γ Θ
  (σ ∙S τ) v = L.substT τ (σ v)

  run-id : (n : L.Nf Γ a) → run L.idS n ≡ n
  run-id n = cong L.nf (S.subst-id (L.embed n)) ∙ K.normal-stable n

  run-comp : (σ : L.Sub Γ Δ) (τ : L.Sub Δ Θ) (n : L.Nf Γ a) →
    run τ (run σ n) ≡ run (σ ∙S τ) n
  run-comp σ τ n =
    E.nf-invariant (S.subst-eq τ (L.eq-sym (P.normalizes (L.substT σ (L.embed n))))) ∙
    cong L.nf (S.subst-comp σ τ (L.embed n))

  ext : {σ τ : L.Sub Γ Δ} → (∀ {b} (v : L.Var Γ b) → σ v L.≈ τ v) →
    (n : L.Nf Γ a) → run σ n ≡ run τ n
  ext e n = E.nf-invariant (S.pointwise-subst e (L.embed n))

  lift-ext : {σ τ : L.Sub Γ Δ} → (∀ {b} (v : L.Var Γ b) → σ v L.≈ τ v) →
    ∀ {b} (v : L.Var (Γ L.▻ a) b) → L.liftS σ v L.≈ L.liftS τ v
  lift-ext e L.vz = L.eq-refl
  lift-ext e (L.vs v) = S.rename-eq L.wk (e v)

  wire-ext : {σ τ : L.Sub Γ Δ} → (∀ {b} (v : L.Var Γ b) → σ v L.≈ τ v) →
    (d : Operands Γ) → wire σ d ≡ wire τ d
  wire-ext e (frame k w d c) i = frame (ext e k i) (ext e w i) (ext (lift-ext e) d i) (ext (lift-ext e) c i)

  wire-id : (d : Operands Γ) → wire L.idS d ≡ d
  wire-id {Γ = Γ} (frame k w d c) i = frame (run-id k i) (run-id w i) (bound d i) (bound c i)
    where
    bound : ∀ {b} (n : L.Nf (Γ L.▻ L.ticket) b) → run (L.liftS L.idS) n ≡ n
    bound n = cong L.nf (S.subst-cong S.lift-idS (L.embed n)) ∙ run-id n

  wire-comp : (σ : L.Sub Γ Δ) (τ : L.Sub Δ Θ) (d : Operands Γ) →
    wire τ (wire σ d) ≡ wire (σ ∙S τ) d
  wire-comp σ τ (frame k w d c) i = frame (run-comp σ τ k i) (run-comp σ τ w i) (bound d i) (bound c i)
    where
    bound : ∀ {b} (n : L.Nf (_ L.▻ L.ticket) b) →
      run (L.liftS τ) (run (L.liftS σ) n) ≡ run (L.liftS (σ ∙S τ)) n
    bound n = run-comp (L.liftS σ) (L.liftS τ) n ∙
      cong L.nf (S.subst-cong (S.lift-sub-comp σ τ) (L.embed n))

-- These paths compare all four written normal programs at once.
move-id : {T : Tel Γ} (v : Valid T) (d : Operands Γ) → move (M.identity v) d ≡ d
move-id v d = wire-ext (λ x → L.eq-sym (P.normalizes (L.var x))) d ∙ wire-id d

move-compose : {T : Tel Γ} {U : Tel Δ} {Z : Tel Θ}
  (v : Valid T) (w : Valid Z) (f : M.Map T U) (g : M.Map U Z) (d : Operands Γ) →
  move g (move f d) ≡ move (M.compose v w f g) d
move-compose v w f g d = wire-comp σ τ d ∙ wire-ext (λ x → P.normalizes ((σ ∙S τ) x)) d
  where
  σ = N.writeSub (M.code f)
  τ = N.writeSub (M.code g)
