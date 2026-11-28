{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSliceOrigins where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; invEq; fiber)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; Σ-cong-equiv-snd; fiberProjEquiv)
import PureLambdaSyntax as L
import GenerativeEmbedding
import GenerativeSliceEvidence
import GenerativeSliceDescent
import GenerativeAnnotatedScope as C
import GenerativeSupportMask as M
import GenerativeSupportOverlap as I
open import GenerativeSupportClosure using (Closed)

private
  module Locations {ℓ} {A B X : Type ℓ} (E : A → Type ℓ) (F : B → Type ℓ)
    (Q : ((Σ A E) × (Σ B F)) → Type ℓ) (merged : X ≃ (Σ _ Q)) where
    payments : A × B → Type ℓ
    payments (a , b) = Σ[ p ∈ E a ] Σ[ q ∈ F b ] Q ((a , p) , b , q)

    arrange : Σ _ Q ≃ Σ _ payments
    arrange = isoToEquiv (iso
      (λ { (((a , p) , b , q) , h) → (a , b) , p , q , h })
      (λ { ((a , b) , p , q , h) → ((a , p) , b , q) , h }) (λ _ → refl) (λ _ → refl))

    capture : X → A × B
    capture z = fst (fst (merged ∙ₑ arrange) z)

    cut : (a : A) (b : B) → fiber capture (a , b) ≃ payments (a , b)
    cut a b = Σ-cong-equiv-fst {B = λ z → fst z ≡ (a , b)} (merged ∙ₑ arrange)
      ∙ₑ invEquiv (fiberProjEquiv _ payments (a , b))

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  private
    module Sem = GenerativeEmbedding.Model Key Ticket Answers using (module D; module I; worlds)
    module D = Sem.D using (Env; renEnv)
    module W = Sem.I using (World; env)
    module Sel = GenerativeSliceEvidence.Model Key Ticket Answers using (visible)
    module Law = GenerativeSliceDescent.Model Key Ticket Answers using (module At)

  module Branches {Γ} (s : C.ScopeCode Γ) (m n : M.Mask Γ) (h : Closed s m) (k : Closed s n) where
    West = Sem.worlds (Sel.visible s m h)
    East = Sem.worlds (Sel.visible s n k)

    module Candidate (ρ : D.Env Γ) where
      module J = Law.At.Branches s ρ m n h k using (West; East; Union; Shared; left; right; glue)
      west : W.World West → Type ℓ
      west x = Path (D.Env (M.select m)) (W.env West x) (D.renEnv (M.include m) ρ)
      east : W.World East → Type ℓ
      east y = Path (D.Env (M.select n)) (W.env East y) (D.renEnv (M.include n) ρ)
      module Join = Locations west east (λ z → Path J.Shared (J.left (fst z)) (J.right (snd z))) J.glue
        using (payments; capture; cut)

    -- These two independently captured worlds need not already be the
    -- projections of a known run. A reconstruction can choose its origin.
    module Arrivals (x : W.World West) (y : W.World East) where
      Origins = Σ[ ρ ∈ D.Env Γ ] Candidate.west ρ x × Candidate.east ρ y

      Comparison : Origins → Type ℓ
      Comparison (ρ , p , q) = Path (Candidate.J.Shared ρ)
        (Candidate.J.left ρ (x , p)) (Candidate.J.right ρ (y , q))

      Reconstructions = Σ[ ρ ∈ D.Env Γ ] fiber (Candidate.Join.capture ρ) (x , y)

      private
        Paid = Σ[ ρ ∈ D.Env Γ ] Candidate.Join.payments ρ (x , y)
        pack : Paid → Σ Origins Comparison
        pack (ρ , p , q , u) = (ρ , p , q) , u
        unpack : Σ Origins Comparison → Paid
        unpack ((ρ , p , q) , u) = ρ , p , q , u

      -- The two independent tracks to the candidate raw coordinates and
      -- the path between their *paid* shared observations are all retained.
      classify : Reconstructions ≃ Σ Origins Comparison
      classify = Σ-cong-equiv-snd (λ (ρ : D.Env Γ) → Candidate.Join.cut ρ x y) ∙ₑ
        isoToEquiv (iso pack unpack (λ _ → refl) (λ _ → refl))

      origin : Reconstructions → Origins
      origin z = fst (fst classify z)

      fixed-origin : (o : Origins) → fiber origin o ≃ Comparison o
      fixed-origin o = Σ-cong-equiv-fst {B = λ z → fst z ≡ o} classify
        ∙ₑ invEquiv (fiberProjEquiv Origins Comparison o)

      regraft : (o : Origins) → Comparison o → fiber origin o
      regraft o = invEq (fixed-origin o)
