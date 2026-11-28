{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeNativeSpecialization where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.List.Base using (List; _∷_; length; map; _++_)
open import Cubical.Data.Sigma.Base using (_×_)
import PureLambdaSyntax as L
import PureLambdaStructure as St
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as Z
import GenerativeRequestSubstitution as Move
import GenerativeRequestSource as S
import GenerativeGroundSelectors as Q
import GenerativeGroundOwnership as O
import GenerativeGroundStore as Store
import GenerativeNativeImage as Image
import GenerativeNativePlan as Native
open Store using (module D)

-- The resident source may have arbitrary Π/Σ variables. A written map gives
-- their code over the finite captured cells. Only the final captured telescope
-- has to consist of name and ticket slots. There is no numeric serialization
-- of an opaque host function.
module Capture {Γ Δ} {T : G.Tel Γ} {U : G.Tel Δ} (g : Q.Ground Δ) (valid : G.Valid U)
  (σ : L.Sub Γ Δ) (fit : Z.SubFit T U σ) (req : S.Request T) (ρ : D.Env Δ) where

  closed : S.Request U
  closed = Move.substitute {T = T} {U} σ fit req

  module Run = Native.Closed g valid closed ρ
  private module Src = S.Request req

  read-at : D.Env Γ
  read-at = D.subEnv σ ρ

  key : Native.Plan.key Run.resident ≡ D.eval Src.key read-at
  key = Run.key-correct ∙ D.substitution σ Src.key ρ

  warrant : Native.Plan.warrant Run.resident ≡ D.eval Src.permit read-at
  warrant = Run.warrant-correct ∙ D.substitution σ Src.permit ρ

  private
    under : ∀ {a} (t : L.Term (Γ L.▻ L.ticket) a) (x : ℕ) →
      D.eval (L.substT (L.liftS σ) t) (D.extend ρ x) ≡ D.eval t (D.extend read-at x)
    under t x = D.substitution (L.liftS σ) t (D.extend ρ x)
      ∙ cong (D.eval t) (λ i v → D.sub-extend σ ρ x v i)

  continuation : (x : ℕ) →
    (Native.Plan.destination Run.resident ≡ D.eval Src.destination (D.extend read-at x)) ×
    (Native.answer (Native.Plan.action Run.resident) x ≡ D.eval Src.callback (D.extend read-at x))
  continuation x = (fst (Run.continuation-correct x) ∙ under Src.destination x) ,
    (snd (Run.continuation-correct x) ∙ under Src.callback x)

-- Staged closure conversion emits identical native image words, including
-- the exact same external clock bytecode. Both intermediate source scopes
-- are arbitrary. The checked terms that close over their slots may be higher
-- order and are normalized after the last capture.
module Stages {Γ Δ Θ} {T : G.Tel Γ} {U : G.Tel Δ} {V : G.Tel Θ}
  (σ : L.Sub Γ Δ) (f : Z.SubFit T U σ) (τ : L.Sub Δ Θ) (h : Z.SubFit U V τ)
  (g : Q.Ground Θ) (valid : G.Valid V) (req : S.Request T) where

  once twice : S.Request V
  once = Move.substitute {T = T} {V} (λ v → L.substT τ (σ v)) (Z.compose {T = T} {U} {V} f h) req
  twice = Move.substitute {T = U} {V} τ h (Move.substitute {T = T} {U} σ f req)

  private
    module Src = S.Request req
    under : ∀ {a} (u : L.Term (Γ L.▻ L.ticket) a) →
      L.substT (L.liftS τ) (L.substT (L.liftS σ) u) ≡ L.substT (L.liftS (λ v → L.substT τ (σ v))) u
    under u = St.subst-comp (L.liftS σ) (L.liftS τ) u ∙ St.subst-cong (St.lift-sub-comp σ τ) u

  selectors : Q.lower g twice ≡ Q.lower g once
  selectors i = Q.slots (Q.key-slot g (St.subst-comp σ τ Src.key i))
    (Q.ticket-slot g (St.subst-comp σ τ Src.permit i))
    (Q.key-slot (Q.ticketG g) (under Src.destination i))
    (Q.ticket-slot (Q.ticketG g) (under Src.callback i))

  image : (ρ : D.Env Θ) (home : Bool) (route : List Bool) →
    Image.packet g valid twice ρ home route ≡ Image.packet g valid once ρ home route
  image ρ home route = cong (λ x → Q.words x ++ (
    Image.bit home ∷ length route ∷ (map Image.bit route ++ (Store.width layout ∷ Store.rows layout ρ)))) selectors
    where layout = O.lower-layout g V
