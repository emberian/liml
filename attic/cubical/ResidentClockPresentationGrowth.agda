{-# OPTIONS --cubical --safe --guardedness #-}
module ResidentClockPresentationGrowth where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (_≃_; fiber; invEquiv; isEquiv; _∙ₑ_)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma using (Σ-cong-equiv-fst; Σ-cong-equiv-snd; fiberProjEquiv)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.HITs.GroupoidTruncation as Tr
import ResidentClockPresentation as Clock

-- The old certificate may mention the old relation witnesses themselves.
-- Reconstructing an extension must preserve that particular certificate.
private
  module Relative {a b o w} {A : Type a} {B : Type b} {O : Type o}
    (forget : A → B) (before : B ≃ O) (W : O → Type w)
    (new : (a : A) → W (fst before (forget a)))
    (complete : isEquiv (λ a → fst before (forget a) , new a)) {k} (K : O → Type k) where
    restrict : Σ A (λ a → K (fst before (forget a))) → Σ B (λ b → K (fst before b))
    restrict (a , k) = forget a , k

    classify : (old : Σ B (λ b → K (fst before b))) →
      fiber restrict old ≃ W (fst before (fst old))
    classify old = Σ-cong-equiv-snd (λ a → congEquiv before-pin)
      ∙ₑ Σ-cong-equiv-fst {B = λ a → fst a ≡ fst before-pin old} after-pin
      ∙ₑ invEquiv (fiberProjEquiv (Σ O K) (λ s → W (fst s)) (fst before-pin old))
      where
      before-pin = Σ-cong-equiv-fst {B = K} before
      after-pin : Σ A (λ a → K (fst before (forget a))) ≃ Σ (Σ O K) (λ old → W (fst old))
      after-pin = Σ-cong-equiv-fst {B = λ d → K (fst d)} (_ , complete)
        ∙ₑ isoToEquiv (iso (λ { ((o , w) , k) → (o , k) , w })
          (λ { ((o , k) , w) → (o , w) , k }) (λ _ → refl) (λ _ → refl))

module Extension {ℓ r s} {Cut : Type ℓ} {Name : Cut → Cut → Type ℓ}
  {R : Type r} {S : Type s}
  (prior : R → Clock.Graph.Equation Cut Name)
  (fresh : S → Clock.Graph.Equation Cut Name) where
  module G = Clock.Graph Cut Name
  module Old = G.Laws R prior

  both : R ⊎ S → G.Equation
  both (inl r) = prior r
  both (inr s) = fresh s
  module New = G.Laws (R ⊎ S) both

  include : Old.Skeleton → New.Skeleton
  include (Old.keep x) = New.keep x
  include (Old.cell j i k) = New.cell (inl j) i k

  include₁ : Old.Presented → New.Presented
  include₁ = Tr.rec Tr.squash₃ (λ z → Tr.∣ include z ∣₃)

  module Raw {e} (P : New.Skeleton → Type e) where
    module O = Old.Raw (λ z → P (include z))
    module N = New.Raw P
    open G.Equation

    Fresh : Σ O.Before O.Guards → Type _
    Fresh (old , _) = (j : S) → SquareP (λ i k → P (New.cell (inr j) i k))
      (λ k → old (G.route (lhs (fresh j)) k)) (λ k → old (G.route (rhs (fresh j)) k))
      (λ _ → old (G.Free.node (start (fresh j)))) (λ _ → old (G.Free.node (finish (fresh j))))

    split : Σ N.Before N.Guards ≃ Σ (Σ O.Before O.Guards) Fresh
    split = isoToEquiv (iso (λ { (old , all) → (old , (λ j → all (inl j))) , (λ j → all (inr j)) })
      (λ { ((old , paid) , new) → old , λ { (inl j) → paid j ; (inr j) → new j } })
      (λ _ → refl) (λ { (old , all) → cong (old ,_) (funExt λ { (inl j) → refl ; (inr j) → refl }) }))

    forget : N.After → O.After
    forget f z = f (include z)

    module Receipt {k} (K : Σ O.Before O.Guards → Type k) = Relative forget O.coordinates Fresh
      (λ f j i k → f (New.cell (inr j) i k)) (snd (N.coordinates ∙ₑ split)) K

  module Quotient {e} (P : New.Presented → Type e) (gpd : ∀ z → isGroupoid (P z)) where
    module O = Old.Quotient (λ z → P (include₁ z)) (λ z → gpd (include₁ z))
    module N = New.Quotient P gpd
    module Two = Raw (λ z → P Tr.∣ z ∣₃)

    forget : N.After → O.After
    forget f z = f (include₁ z)

    module Receipt {k} (K : Σ Two.O.Before Two.O.Guards → Type k) = Relative forget O.coordinates Two.Fresh
      (λ f j i k → f Tr.∣ New.cell (inr j) i k ∣₃) (snd (N.coordinates ∙ₑ Two.split)) K
