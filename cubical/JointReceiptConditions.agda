{-# OPTIONS --cubical --safe --guardedness #-}
module JointReceiptConditions where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; invEq; retEq; fiber)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Sigma using (_×_; Σ-cong-equiv-fst; Σ-cong-equiv-snd; ΣPath≃PathΣ; Σ-contractFst)
open import Cubical.Data.Bool using (Bool; false; true; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (Unit; tt)
import JointOccurrenceDescent as J

-- Two instruments may legitimately report different values. If an authored
-- operation additionally requires a relation on the pair actually joined,
-- its evidence survives as a new dependent field over the selected origin path.
module WithCondition {o l r c} {O : Type o} (L : O → Type l) (R : O → Type r)
  (condition : J.Occurrences.Joint L R → Type c) where
  module M = J.Occurrences L R

  publish : Σ M.Joint condition → M.Marginals
  publish z = M.separate (fst z)

  selected : (m : M.Marginals) → M.Same m → M.Joint
  selected m p = fst (invEq (M.guard m) p)

  residual : (m : M.Marginals) → fiber publish m ≃ (Σ[ p ∈ M.Same m ] condition (selected m p))
  residual m = isoToEquiv
    (iso (λ { ((z , paid) , receipt) → (z , receipt) , paid })
         (λ { ((z , receipt) , paid) → (z , paid) , receipt })
         (λ _ → refl) (λ _ → refl))
    ∙ₑ Σ-cong-equiv-snd (λ z → pathToEquiv (λ i → condition
        (fst (retEq (M.guard m) z (~ i)))))
    ∙ₑ Σ-cong-equiv-fst {B = λ p → condition (selected m p)} (M.guard m)

-- A stronger publication duplicates the very same reading. Fixed receipts
-- then require both origin agreement and value transport along that origin.
module SameReading {o v} {O : Type o} (V : O → Type v) where
  Receipt = Σ O V
  publish : Receipt → Receipt × Receipt
  publish x = x , x

  private
    cone : (x : Receipt) → isContr (Σ[ y ∈ Receipt ] (y ≡ x))
    cone x .fst = x , refl
    cone x .snd (y , p) i = p (~ i) , λ j → p (~ i ∨ j)

  compare : (x y : Receipt) → fiber publish (x , y) ≃ (x ≡ y)
  compare x y = isoToEquiv
    (iso (λ { (z , p) → (z , cong fst p) , cong snd p })
         (λ { ((z , l) , r) → z , λ i → l i , r i })
         (λ _ → refl) (λ _ → refl))
    ∙ₑ Σ-contractFst {B = λ z → fst z ≡ y} (cone x)

  guard : (i j : O) (l : V i) (r : V j) → fiber publish ((i , l) , (j , r)) ≃
    (Σ[ p ∈ (i ≡ j) ] PathP (λ t → V (p t)) l r)
  guard i j l r = compare (i , l) (j , r) ∙ₑ invEquiv ΣPath≃PathΣ

module Discrete where
  module Different = J.Occurrences {Occurrence = Unit} (λ _ → Bool) (λ _ → Bool)
  module Shared = SameReading {O = Unit} (λ _ → Bool)

  reports : Different.Marginals
  reports = (tt , false) , (tt , true)

  jointly-present : fiber Different.separate reports
  jointly-present = (tt , false , true) , refl

  inconsistent-copy : fiber Shared.publish reports → ⊥
  inconsistent-copy w = false≢true (cong snd (fst (Shared.compare _ _) w))
