{-# OPTIONS --cubical --safe --guardedness #-}
module RelationalReachability where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; invEquiv; fiber; propBiimpl→Equiv; _∙ₑ_)
open import Cubical.Foundations.Equiv.Fiberwise using (recognizeId)
open import Cubical.Foundations.HLevels using (isPropΠ; isOfHLevelRespectEquiv)
open import Cubical.Functions.Embedding using (isEmbedding; hasPropFibers→isEmbedding)
open import Cubical.Data.Empty as Empty using (⊥; isProp⊥)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Data.Sigma using (_×_; Σ-contractFst; Σ-cong-equiv-snd)
open import Cubical.Data.Sum using (_⊎_; inl; inr; ⊎-equiv)
import FirstUnmatchedReply
import RelationalPlay
import ResidentProtocol as RP

-- A classification of a whole target receipt induces the same disjunction
-- on witnessed reachability, retaining the witness at its *particular* receipt.
module Analysis {w₀ c₀ r₀ w₁ c₁ r₁}
                (S : RP.Signature w₀ c₀ r₀) (T : RP.Signature w₁ c₁ r₁)
                {e a b z} (B : RelationalPlay.Between.Bridge S T e)
                {A : RP.Signature.World S → Type a} {D : RP.Signature.World T → Type b}
                (ValueR : ∀ {x y} → RelationalPlay.Between.Bridge.WorldR B x y →
                          A x → D y → Type z) where
  open FirstUnmatchedReply.Analysis S T B ValueR
  open P.Lifted B ValueR

  module _ (choose : DecideSources) {x y s p q} (d : ProgramR {x} {y} s p q)
           {f} (Q : R.Play q → Type f) (carry : (ρ : L.Play p) → isContr (RightLifts d ρ)) where
    private
      New = Σ[ τ ∈ R.Play q ] (FirstUnmatched d τ × Q τ)
      Known = Σ[ τ ∈ R.Play q ] (LeftLifts d τ × Q τ)
      Tagged = Σ[ τ ∈ R.Play q ] ((LeftLifts d τ ⊎ FirstUnmatched d τ) × Q τ)

      split : Iso Tagged (Known ⊎ New)
      Iso.fun split (τ , inl old , v) = inl (τ , old , v)
      Iso.fun split (τ , inr first , v) = inr (τ , first , v)
      Iso.inv split (inl (τ , old , v)) = τ , inl old , v
      Iso.inv split (inr (τ , first , v)) = τ , inr first , v
      Iso.rightInv split (inl old) = refl
      Iso.rightInv split (inr fresh) = refl
      Iso.leftInv split (τ , inl old , v) = refl
      Iso.leftInv split (τ , inr fresh , v) = refl

      by-source : Iso Known (Σ[ ρ ∈ L.Play p ] Σ[ target ∈ RightLifts d ρ ] Q (target .fst))
      Iso.fun by-source (τ , (ρ , h) , v) = ρ , (τ , h) , v
      Iso.inv by-source (ρ , (τ , h) , v) = τ , (ρ , h) , v
      Iso.rightInv by-source _ = refl
      Iso.leftInv by-source _ = refl

    old-or-new : (Σ[ τ ∈ R.Play q ] Q τ) ≃
                 ((Σ[ ρ ∈ L.Play p ] Q (carry ρ .fst .fst)) ⊎
                  (Σ[ τ ∈ R.Play q ] (FirstUnmatched d τ × Q τ)))
    old-or-new =
      Σ-cong-equiv-snd (λ τ → invEquiv (Σ-contractFst {B = λ _ → Q τ} (partition choose d τ)))
      ∙ₑ isoToEquiv split
      ∙ₑ ⊎-equiv (isoToEquiv by-source ∙ₑ
                   Σ-cong-equiv-snd (λ ρ → Σ-contractFst {B = λ target → Q (target .fst)} (carry ρ)))
                 (idEquiv New)

  module Image (choose : DecideSources) {x y s p q} (d : ProgramR {x} {y} s p q)
               (carry : (ρ : L.Play p) → isContr (RightLifts d ρ)) where
    replay : L.Play p → R.Play q
    replay ρ = carry ρ .fst .fst

    -- The fundamental theorem of identity types identifies a supplied
    -- receipt comparison with an actual path out of the canonical replay.
    comparison : (ρ : L.Play p) (τ : R.Play q) → (replay ρ ≡ τ) ≃ PlayR d ρ τ
    comparison ρ = recognizeId (PlayR d ρ) (carry ρ .fst .snd) (carry ρ)

    predecessors : (τ : R.Play q) → fiber replay τ ≃ LeftLifts d τ
    predecessors τ = Σ-cong-equiv-snd (λ ρ → comparison ρ τ)

    private
      unique-or-empty : (τ : R.Play q) → isProp (LeftLifts d τ)
      unique-or-empty τ with classify choose d τ
      ... | inl c = isContr→isProp c
      ... | inr obstruction = λ source _ → Empty.rec (no-source d τ obstruction source)

    embedding : isEmbedding replay
    embedding = hasPropFibers→isEmbedding λ τ →
      isOfHLevelRespectEquiv 1 (invEquiv (predecessors τ)) (unique-or-empty τ)

    paths : (ρ σ : L.Play p) → (ρ ≡ σ) ≃ (replay ρ ≡ replay σ)
    paths ρ σ = cong replay , embedding ρ σ

    complement : (τ : R.Play q) → FirstUnmatched d τ ≃ (fiber replay τ → ⊥)
    complement τ = propBiimpl→Equiv (first-is-prop d τ) (isPropΠ λ _ → isProp⊥)
      (λ first path → no-source d τ first (predecessors τ .fst path)) from-empty
      where
      from-empty : (fiber replay τ → ⊥) → FirstUnmatched d τ
      from-empty absent with classify choose d τ
      ... | inl c = Empty.rec (absent (invEquiv (predecessors τ) .fst (c .fst)))
      ... | inr obstruction = obstruction
