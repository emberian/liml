{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSliceOriginPayments where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEq; invEquiv; fiber)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; fiberProjEquiv)
import GenerativeAnnotatedScope as C
import GenerativeEmbedding
import GenerativeRawSliceCoordinates
import GenerativeSliceOrigins
import GenerativeSupportMask as M
open import GenerativeSupportClosure using (Closed)

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  private
    module Raw = GenerativeRawSliceCoordinates.Model Key Ticket using (module Branches; module Partition)
    module Cuts = GenerativeSliceOrigins.Model Key Ticket Answers using (module Branches)
    module Sem = GenerativeEmbedding.Model Key Ticket Answers using (module I)

  module At {Γ} (s : C.ScopeCode Γ) (m n : M.Mask Γ) (h : Closed s m) (k : Closed s n) where
    private module B = Cuts.Branches s m n h k using (West; East; module Arrivals)
    private module P = Raw.Branches m n using (written; module R)

    module Arrivals (x : Sem.I.World B.West) (y : Sem.I.World B.East) where
      private module Run = B.Arrivals x y using (Origins; classify; Comparison; Reconstructions)
      private
        raw-x = Sem.I.env B.West x
        raw-y = Sem.I.env B.East y

      Coordinates = Path P.R.Shared (P.R.left raw-x) (P.R.right raw-y) × Raw.Partition.Missing (M.join m n)
      raw : Run.Origins ≃ Coordinates
      raw = P.written raw-x raw-y

      -- The raw history determines the actual paid observations being
      -- compared. A higher path comparing them is a separate obligation.
      Payment : Coordinates → Type ℓ
      Payment c = Run.Comparison (invEq raw c)

      classify : Run.Reconstructions ≃ Σ Coordinates Payment
      classify = Run.classify ∙ₑ invEquiv (Σ-cong-equiv-fst {B = Run.Comparison} (invEquiv raw))

      coordinates : Run.Reconstructions → Coordinates
      coordinates r = fst (fst classify r)

      debt : (c : Coordinates) → fiber coordinates c ≃ Payment c
      debt c = Σ-cong-equiv-fst {B = λ z → fst z ≡ c} classify ∙ₑ invEquiv (fiberProjEquiv Coordinates Payment c)

      reopen : (c : Coordinates) → Payment c → fiber coordinates c
      reopen c = invEq (debt c)
