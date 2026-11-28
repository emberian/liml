{-# OPTIONS --cubical --safe --guardedness #-}
module FirstUnmatchedReply where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isContrRetract; isContrΣ; isPropΠ; isPropΣ; Π-contractDom)
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; _∙ₑ_; equivΠCod)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Empty as Empty using (⊥; isProp⊥)
open import Cubical.Data.Sigma using (_×_; ≃-×)
open import Cubical.Data.Sum.Properties using (isProp⊎)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Unit.Base using (tt*)
import ResidentProtocol as RP
import RelationalPlay

module Analysis {w₀ c₀ r₀ w₁ c₁ r₁}
                (S : RP.Signature w₀ c₀ r₀) (T : RP.Signature w₁ c₁ r₁)
                {e a b z} (B : RelationalPlay.Between.Bridge S T e)
                {A : RP.Signature.World S → Type a} {D : RP.Signature.World T → Type b}
                (ValueR : ∀ {x y} → RelationalPlay.Between.Bridge.WorldR B x y →
                          A x → D y → Type z) where
  module P = RelationalPlay.Between S T
  module L = P.L
  module R = P.R
  open P.Bridge B
  open P.Lifted B ValueR

  AnswerSources : ∀ {x y s c d} (o : CommandR {x} {y} s c d) → R.Answer y d → Type (ℓ-max r₀ e)
  AnswerSources {x = x} {c = c} o u = Σ[ v ∈ L.Answer x c ] AnswerR o v u

  LeftLifts : ∀ {x y s p q} (d : ProgramR {x} {y} s p q) → R.Play q → Type (ℓ-max r₀ e)
  LeftLifts {p = p} d τ = Σ[ ρ ∈ L.Play p ] PlayR d ρ τ

  -- This decision concerns a specific received answer and the evidence for
  -- its source. The source and target signatures may have arbitrary higher paths.
  DecideSources = ∀ {x y s c d} (o : CommandR {x} {y} s c d) (u : R.Answer y d) →
                    isContr (AnswerSources o u) ⊎ (AnswerSources o u → ⊥)

  -- A certificate follows the actual run through earlier replies, each with
  -- its unique predecessor. It stops at the first reply with no predecessor.
  FirstUnmatched : ∀ {x y s p q} (d : ProgramR {x} {y} s p q) → R.Play q → Type (ℓ-max r₀ e)
  FirstUnmatched (retR _) _ = Lift {j = ℓ-max r₀ e} ⊥
  FirstUnmatched (callR o k) (u , τ) =
    (AnswerSources o u → ⊥) ⊎
      (Σ[ origin ∈ isContr (AnswerSources o u) ]
        FirstUnmatched (k (origin .fst .fst) u (origin .fst .snd)) τ)

  no-source : ∀ {x y s p q} (d : ProgramR {x} {y} s p q) (τ : R.Play q) →
              FirstUnmatched d τ → LeftLifts d τ → ⊥
  no-source (retR _) _ obstruction _ = lower obstruction
  no-source (callR o k) (u , τ) (inl missing) ((v , ρ) , t , h) = missing (v , t)
  no-source (callR o k) (u , τ) (inr (origin , later)) ((v , ρ) , t , h) =
    no-source (k (origin .fst .fst) u (origin .fst .snd)) τ later
      (subst (λ vt → LeftLifts (k (vt .fst) u (vt .snd)) τ) (sym (origin .snd (v , t))) (ρ , h))

  classify : DecideSources → ∀ {x y s p q} (d : ProgramR {x} {y} s p q) (τ : R.Play q) →
             isContr (LeftLifts d τ) ⊎ FirstUnmatched d τ
  classify choose (retR _) _ = inl ((tt* , tt*) , λ { (tt* , tt*) → refl })
  classify choose (callR o k) (u , τ) with choose o u
  ... | inr missing = inr (inl missing)
  ... | inl origin with classify choose (k (origin .fst .fst) u (origin .fst .snd)) τ
  ...   | inr later = inr (inr (origin , later))
  ...   | inl tail =
    inl (isContrRetract (λ { ((v , ρ) , t , h) → (v , t) , ρ , h })
                        (λ { ((v , t) , ρ , h) → (v , ρ) , t , h })
                        (λ _ → refl)
                        (isContrΣ origin λ vt →
                          subst (λ a → isContr (LeftLifts (k (a .fst) u (a .snd)) τ))
                                (origin .snd vt) tail))

  cover-grown : DecideSources → ∀ {f x y s p q} (d : ProgramR {x} {y} s p q)
                (Q : R.Play q → Type f) →
                ((ρ : L.Play p) (τ : R.Play q) → PlayR d ρ τ → Q τ) →
                ((τ : R.Play q) → FirstUnmatched d τ → Q τ) →
                (τ : R.Play q) → Q τ
  cover-grown choose d Q old fresh τ with classify choose d τ
  ... | inl ((ρ , h) , _) = old ρ τ h
  ... | inr first = fresh τ first

  first-is-prop : ∀ {x y s p q} (d : ProgramR {x} {y} s p q) (τ : R.Play q) → isProp (FirstUnmatched d τ)
  first-is-prop (retR _) _ f = Empty.rec (lower f)
  first-is-prop (callR o k) (u , τ) =
    isProp⊎ (isPropΠ λ _ → isProp⊥)
      (isPropΣ isPropIsContr λ origin → first-is-prop (k (origin .fst .fst) u (origin .fst .snd)) τ)
      (λ missing later → missing (later .fst .fst))

  -- Classification is canonical. Prefix certificates carry their actual
  -- witnesses, whose uniqueness along paths is part of the theorem.
  partition : DecideSources → ∀ {x y s p q} (d : ProgramR {x} {y} s p q) (τ : R.Play q) →
              isContr (LeftLifts d τ ⊎ FirstUnmatched d τ)
  partition choose d τ with classify choose d τ
  ... | inl c = inl (c .fst) , isProp⊎ (isContr→isProp c) (first-is-prop d τ)
                                      (λ old first → no-source d τ first old) (inl (c .fst))
  ... | inr first = inr first , isProp⊎ (λ old _ → Empty.rec (no-source d τ first old)) (first-is-prop d τ)
                                        (λ old other → no-source d τ other old) (inr first)

  -- Obligations may themselves be higher types. Splitting and reconstructing
  -- retain the complete proof, as witnessed by the two inverse laws.
  module Obligations (choose : DecideSources) {x y s p q} (d : ProgramR {x} {y} s p q)
                     {f} (Q : R.Play q → Type f) where
    Known = (τ : R.Play q) → LeftLifts d τ → Q τ
    New = (τ : R.Play q) → FirstUnmatched d τ → Q τ

    case-at : Known × New → (τ : R.Play q) → LeftLifts d τ ⊎ FirstUnmatched d τ → Q τ
    case-at obligations τ (inl old) = obligations .fst τ old
    case-at obligations τ (inr fresh) = obligations .snd τ fresh

    restrict : ((τ : R.Play q) → Q τ) → Known × New
    restrict f = (λ τ _ → f τ) , (λ τ _ → f τ)

    reconstruct : Known × New → (τ : R.Play q) → Q τ
    reconstruct fs τ = case-at fs τ (partition choose d τ .fst)

    restrict-reconstruct : (fs : Known × New) → restrict (reconstruct fs) ≡ fs
    restrict-reconstruct fs i .fst τ old = case-at fs τ (partition choose d τ .snd (inl old) i)
    restrict-reconstruct fs i .snd τ fresh = case-at fs τ (partition choose d τ .snd (inr fresh) i)

    private
      case-constant : (g : (τ : R.Play q) → Q τ) (τ : R.Play q) (tag : LeftLifts d τ ⊎ FirstUnmatched d τ) →
                      case-at (restrict g) τ tag ≡ g τ
      case-constant g τ (inl _) = refl
      case-constant g τ (inr _) = refl

    equivalent : ((τ : R.Play q) → Q τ) ≃ (Known × New)
    equivalent = isoToEquiv (iso restrict reconstruct restrict-reconstruct
      (λ g → funExt (λ τ → case-constant g τ (partition choose d τ .fst))))

    private
      by-source : Known ≃ ((ρ : L.Play p) (target : RightLifts d ρ) → Q (target .fst))
      by-source = isoToEquiv (iso
        (λ g ρ target → g (target .fst) (ρ , target .snd))
        (λ g τ source → g (source .fst) (τ , source .snd))
        (λ _ → refl) (λ _ → refl))

    -- When every source run also has a unique forward replay, the known
    -- obligation can be checked entirely on the original program's receipts.
    old-and-new : (carry : (ρ : L.Play p) → isContr (RightLifts d ρ)) →
      ((τ : R.Play q) → Q τ) ≃ (((ρ : L.Play p) → Q (carry ρ .fst .fst)) × New)
    old-and-new carry = equivalent ∙ₑ ≃-×
      (by-source ∙ₑ equivΠCod (λ ρ → Π-contractDom {B = λ target → Q (target .fst)} (carry ρ)))
      (idEquiv New)
