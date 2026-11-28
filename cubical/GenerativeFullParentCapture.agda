{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeFullParentCapture where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEq; invEquiv; fiber)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; Σ-cong-equiv-snd; fiberProjEquiv)
import PureLambdaSyntax as L
import GenerativeAnnotatedScope as C
import GenerativeEmbedding
import GenerativeCaptureSquare
import GenerativeUnpinnedCapture
import GenerativeSliceWorlds
import GenerativeSliceEvidence
import GenerativeRawSliceCoordinates
import GenerativeSubscopeChart as Chart
import GenerativeSupportMask as M
import CarryComposition
open import GenerativeSupportClosure using (Closed)

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  private
    module Sem = GenerativeEmbedding.Model Key Ticket Answers using (module D; module I; worlds)
    module Cost = GenerativeSliceEvidence.Model Key Ticket Answers using (Hidden)
    module Charted = GenerativeCaptureSquare.Model Key Ticket Answers using (module At)
    module Fusion = GenerativeUnpinnedCapture.Model Key Ticket Answers using (module Branches)
    module Archive = GenerativeSliceWorlds.Model Key Ticket Answers using (module At)
    module Raw = GenerativeRawSliceCoordinates.Model Key Ticket using (hidden; hidden-write; module Partition)

  module At {Γ} (s : C.ScopeCode Γ) (m n : M.Mask Γ) (h : Closed s m) (k : Closed s n) where
    private module V = Charted.At s m n h k using (all; ok-all; U; W; E; ru; rw; re)
    private module F = Fusion.Branches s m n h k using (left; right; views; residual; uw; ue)
    private module A = Archive.At s V.all V.ok-all using (Full; project; keep; coordinates; Repairs; world-extensions)

    -- The full capture passes through the ordinary, evidence-preserving
    -- projection onto the union before either branch sees its view.
    expose : A.Full → V.W × V.E
    expose γ = F.views (A.project γ)

    private
      home : A.Full → Sem.D.Env Γ
      home = Sem.I.env (Sem.worlds (C.scope s))

    west-track : (γ : A.Full) → Path (Sem.D.Env (M.select m))
      (V.rw (fst (expose γ))) (Sem.D.renEnv (M.include m) (home γ))
    west-track γ i v = (sym (F.uw (A.project γ) v) ∙ (λ j → A.coordinates γ j (Chart.to-join-left m n v))
      ∙ cong (home γ) (Chart.retains m V.all (M.left m n) v)) i

    east-track : (γ : A.Full) → Path (Sem.D.Env (M.select n))
      (V.re (snd (expose γ))) (Sem.D.renEnv (M.include n) (home γ))
    east-track γ i v = (sym (F.ue (A.project γ) v) ∙ (λ j → A.coordinates γ j (Chart.to-join-right m n v))
      ∙ cong (home γ) (Chart.retains n V.all (M.right m n) v)) i

    Omitted = Raw.Partition.Missing V.all

    module Outside (u : V.U) where
      private
        alternatives = Raw.hidden V.all (V.ru u)

      -- A candidate value for every omitted field determines its raw
      -- parent environment, including the identification of old values.
      origin : Omitted → Sem.D.Env Γ
      origin omitted = fst (invEq alternatives omitted)

      retained-values : (omitted : Omitted) →
        Path (Sem.D.Env (M.select V.all)) (A.keep (origin omitted)) (V.ru u)
      retained-values omitted = snd (invEq alternatives omitted)

      outside-values : (omitted : Omitted) → Path Omitted (Raw.Partition.omit V.all (origin omitted)) omitted
      outside-values = Raw.hidden-write V.all (V.ru u)

      Warrants : Omitted → Type ℓ
      Warrants omitted = Cost.Hidden s V.all (origin omitted)

      extend : fiber A.project u ≃ Σ Omitted Warrants
      extend = A.world-extensions u ∙ₑ invEquiv (Σ-cong-equiv-fst
        {B = λ (z : fiber {B = Sem.D.Env (M.select V.all)} A.keep (V.ru u)) → Cost.Hidden s V.all (fst z)}
        (invEquiv alternatives))

    module Arrivals (x : V.W) (y : V.E) where
      Match = F.left x ≡ F.right y
      private path-space = F.residual x y

      union : Match → V.U
      union path = fst (invEq path-space path)

      Fees : Match → Type ℓ
      Fees path = Σ Omitted (Outside.Warrants (union path))

      -- Every way the two observed worlds could have arisen from a fully
      -- paid parent consists of their living overlap path, the missing raw
      -- coordinates, and receipts at precisely those chosen coordinates.
      parents : fiber expose (x , y) ≃ Σ Match Fees
      parents = CarryComposition.carry-composition F.views A.project (x , y)
        ∙ₑ Σ-cong-equiv-snd (λ (z : fiber F.views (x , y)) → Outside.extend (fst z))
        ∙ₑ invEquiv (Σ-cong-equiv-fst {B = λ (z : fiber F.views (x , y)) → Σ Omitted (Outside.Warrants (fst z))}
           (invEquiv path-space))

      overlap-path : fiber expose (x , y) → Match
      overlap-path z = fst (fst parents z)

      fixed : (path : Match) → fiber overlap-path path ≃ Fees path
      fixed path = Σ-cong-equiv-fst {B = λ z → fst z ≡ path} parents
        ∙ₑ invEquiv (fiberProjEquiv Match Fees path)

      reconstruct : (path : Match) (omitted : Omitted) →
        Outside.Warrants (union path) omitted → fiber overlap-path path
      reconstruct path omitted warrants = invEq (fixed path) (omitted , warrants)
