{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGuardedReadMerge where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; fiber; invEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.List.Base using (_∷_)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; fiberProjEquiv)
import GenerativeGuardedFamily as Source
import GenerativeGuardedFamilyMeaning as Meaning

-- Both old branches recorded the permission belonging to their own read.
-- Rebuilding an actual common receipt must account for that history.
module Fork {ℓ} (Grant : Type ℓ) (A B : Grant → Type ℓ) where
  Split = Σ Grant A × Σ Grant B
  Joint = Σ[ g ∈ Grant ] A g × B g

  branches : Joint → Split
  branches (g , a , b) = (g , a) , g , b

  Seam : Split → Type ℓ
  Seam ((g , _) , (h , _)) = g ≡ h

  package : Joint → Σ Split Seam
  package x = branches x , refl

  regraft : Σ Split Seam → Joint
  regraft (((g , a) , h , b) , e) = g , a , subst B (sym e) b

  private
    right : (u : Σ Split Seam) → package (regraft u) ≡ u
    right (((g , a) , h , b) , e) =
      J (λ h e → (b : B h) → package (regraft (((g , a) , h , b) , e)) ≡ (((g , a) , h , b) , e))
        (λ b i → ((g , a) , g , substRefl {B = B} b i) , refl) e b

  layout : Joint ≃ Σ Split Seam
  layout = isoToEquiv (iso package regraft right
    (λ { (g , a , b) i → g , a , substRefl {B = B} b i }))

  residual : (u : Split) → fiber branches u ≃ Seam u
  residual u = Σ-cong-equiv-fst {B = λ p → fst p ≡ u} layout ∙ₑ invEquiv (fiberProjEquiv _ Seam u)

module At {ℓ} (sig : Source.Signature) (K P : Type ℓ) (table : Meaning.Over.Registry sig K P) where
  module F = Source.Language sig
  module VM = Meaning.Over.At sig K P table
  open Meaning.Over.Registry table

  module Read {Ω} (ξ : VM.Values Ω) (c : K) (m : F.Method) (p : P)
    (A B : F.Family P (F.result m ∷ Ω)) where
    private
      module J = Fork (Permit c m p) (λ g → VM.Holds A c (read c m p g , ξ))
        (λ g → VM.Holds B c (read c m p g , ξ))

    -- This is the actual diagonal of the interpreted source programs.
    split : VM.Holds (F.ask m p (F.both A B)) c ξ → VM.Holds (F.both (F.ask m p A) (F.ask m p B)) c ξ
    split = J.branches

    -- Coincidence of two output values cannot in general identify the
    -- receipts that paid for those observations. The fiber preserves
    -- every higher path between the two actual read permissions.
    repair : (u : VM.Holds (F.both (F.ask m p A) (F.ask m p B)) c ξ) →
      fiber split u ≃ (fst (fst u) ≡ fst (snd u))
    repair = J.residual
