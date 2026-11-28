{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeMaskDescent where

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; invEq; retEq; fiber)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (≃-×; Σ-cong-equiv-fst; Σ-cong-equiv-snd; fiberProjEquiv)
import PureLambdaSyntax as L
open import GenerativeSupportMask using (Mask; nil; mark; union; join)
open import GenerativeSupportOverlap using (both; meet)

Pullback : ∀ {ℓ} {A B C : Type ℓ} → (A → C) → (B → C) → Type ℓ
Pullback {A = A} {B} f g = Σ[ z ∈ A × B ] f (fst z) ≡ g (snd z)

private
  product-map : ∀ {ℓ} {A B C D : Type ℓ} → (A → B) → (C → D) → A × C → B × D
  product-map f g (x , y) = f x , g y

  tensor : ∀ {ℓ} {A B C D E F : Type ℓ} (f : A → C) (g : B → C) (h : D → F) (k : E → F) →
    (Pullback f g × Pullback h k) ≃ Pullback (product-map f h) (product-map g k)
  tensor f g h k = isoToEquiv (iso
    (λ { (((a , b) , p) , ((d , e) , q)) → ((a , d) , b , e) , (λ i → p i , q i) })
    (λ { (((a , d) , b , e) , p) → ((a , b) , cong fst p) , ((d , e) , cong snd p) })
    (λ _ → refl) (λ _ → refl))

  Side : ∀ {ℓ} → Bool → Type ℓ → Type ℓ
  Side false A = Unit*
  Side true A = A

  west : ∀ {ℓ} (x y : Bool) (A : Type ℓ) → Side x A → Side (both x y) A
  west false _ _ _ = tt*
  west true false _ _ = tt*
  west true true _ a = a

  east : ∀ {ℓ} (x y : Bool) (A : Type ℓ) → Side y A → Side (both x y) A
  east false _ _ _ = tt*
  east true false _ _ = tt*
  east true true _ a = a

  atom : ∀ {ℓ} (x y : Bool) (A : Type ℓ) → Side (union x y) A ≃ Pullback (west x y A) (east x y A)
  atom false false A = isoToEquiv (iso (λ _ → (tt* , tt*) , refl) (λ _ → tt*) (λ _ → refl) (λ _ → refl))
  atom false true A = isoToEquiv (iso (λ y → (tt* , y) , refl) (λ s → snd (fst s)) (λ _ → refl) (λ _ → refl))
  atom true false A = isoToEquiv (iso (λ x → (x , tt*) , refl) (λ s → fst (fst s)) (λ _ → refl) (λ _ → refl))
  atom true true A = isoToEquiv (iso (λ x → (x , x) , refl) (λ s → fst (fst s))
    (λ { ((x , y) , p) i → (x , p i) , (λ j → p (i ∧ j)) }) (λ _ → refl))

module Fields (ℓ : Level) where
  data Slots : L.Ctx → Type (ℓ-suc ℓ) where
    start : Slots L.∅
    add : ∀ {Γ a} → Slots Γ → Type ℓ → Slots (Γ L.▻ a)

  Pay : ∀ {Γ} → Slots Γ → Mask Γ → Type ℓ
  Pay start nil = Unit*
  Pay (add fs A) (mark m x) = Pay fs m × Side x A

  left : ∀ {Γ} (fs : Slots Γ) (m n : Mask Γ) → Pay fs m → Pay fs (meet m n)
  left start nil nil _ = tt*
  left (add fs A) (mark m x) (mark n y) = product-map (left fs m n) (west x y A)

  right : ∀ {Γ} (fs : Slots Γ) (m n : Mask Γ) → Pay fs n → Pay fs (meet m n)
  right start nil nil _ = tt*
  right (add fs A) (mark m x) (mark n y) = product-map (right fs m n) (east x y A)

  -- At a common slot the choice of comparison path remains part of the
  -- two receipts. Erasing the path here would destroy this equivalence
  -- for higher proof spaces.
  glue : ∀ {Γ} (fs : Slots Γ) (m n : Mask Γ) →
    Pay fs (join m n) ≃ Pullback (left fs m n) (right fs m n)
  glue start nil nil = isoToEquiv (iso (λ _ → (tt* , tt*) , refl) (λ _ → tt*) (λ _ → refl) (λ _ → refl))
  glue (add fs A) (mark m x) (mark n y) =
    ≃-× (glue fs m n) (atom x y A) ∙ₑ tensor (left fs m n) (right fs m n) (west x y A) (east x y A)

-- Change all three charts (both views and their intersection). This is
-- necessary for actual projected worlds, whose cut coordinates are
-- carried along by explicit paths.
module Charts {ℓ} {A B C A′ B′ C′ : Type ℓ} (u : A ≃ A′) (v : B ≃ B′) (w : C ≃ C′)
  (f : A → C) (g : B → C) where
  left : A′ → C′
  left a = fst w (f (invEq u a))
  right : B′ → C′
  right b = fst w (g (invEq v b))

  move : Pullback f g ≃ Pullback left right
  move = Σ-cong-equiv-snd (λ { (x , y) → congEquiv w ∙ₑ pathToEquiv (λ i →
    fst w (f (retEq u x (~ i))) ≡ fst w (g (retEq v y (~ i)))) })
    ∙ₑ Σ-cong-equiv-fst {B = λ z → left (fst z) ≡ right (snd z)} (≃-× u v)

module Reconcile {ℓ} {A B C X : Type ℓ} (l : A → C) (r : B → C) (e : X ≃ Pullback l r) where
  views : X → A × B
  views x = fst (fst e x)

  -- Pinning both branch receipts identifies the whole space of merges
  -- with paths between their shared observations.
  residual : (x : A) (y : B) → fiber views (x , y) ≃ (l x ≡ r y)
  residual x y = Σ-cong-equiv-fst {B = λ z → fst z ≡ (x , y)} e
    ∙ₑ invEquiv (fiberProjEquiv _ (λ z → l (fst z) ≡ r (snd z)) (x , y))
