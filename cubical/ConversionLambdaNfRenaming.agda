{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionLambdaNfRenaming where

open import Cubical.Foundations.Prelude hiding (Sub)
import ConversionLambda

module For {ℓ} (Base : Type ℓ) (Constant : ConversionLambda.Over.Sort Base → Type ℓ) where
  open ConversionLambda.Over Base
  open Language Constant

  RenEq : ∀ {Γ Δ} → Ren Γ Δ → Ren Γ Δ → Type ℓ
  RenEq {Γ} r s = ∀ {A} (v : Var Γ A) → r v ≡ s v

  renPath : ∀ {Γ Δ} (r s : Ren Γ Δ) → RenEq r s → _≡_ {A = Ren Γ Δ} r s
  renPath r s p i v = p v i

  neCong : ∀ {Γ Δ A} (r s : Ren Γ Δ) → RenEq r s →
    (n : Ne Γ A) → renNe r n ≡ renNe s n
  neCong r s p n i = renNe (renPath r s p i) n

  nfCong : ∀ {Γ Δ A} (r s : Ren Γ Δ) → RenEq r s →
    (n : Nf Γ A) → renNf r n ≡ renNf s n
  nfCong r s p n i = renNf (renPath r s p i) n

  liftId : ∀ {Γ A} → RenEq {Γ ▻ A} (liftR idR) idR
  liftId {A = A} = splitVar (λ v → liftR {A = A} idR v ≡ v) refl (λ v → refl)

  liftComp : ∀ {Γ Δ Θ A} (r : Ren Γ Δ) (s : Ren Δ Θ) →
    RenEq {Γ ▻ A} (thenR (liftR r) (liftR s)) (liftR (thenR r s))
  liftComp {A = A} r s = splitVar (λ v → liftR s (liftR r v) ≡ liftR {A = A} (thenR r s) v) refl (λ v → refl)

  mutual
    neId : ∀ {Γ A} (n : Ne Γ A) → renNe idR n ≡ n
    neId (head v) = refl
    neId (ncon c) = refl
    neId (n · a) i = neId n i · nfId a i

    nfId : ∀ {Γ A} (n : Nf Γ A) → renNf idR n ≡ n
    nfId (atom n) = cong atom (neId n)
    nfId (abs b) = cong abs (nfCong (liftR idR) idR liftId b ∙ nfId b)

  mutual
    neComp : ∀ {Γ Δ Θ A} (r : Ren Γ Δ) (s : Ren Δ Θ) (n : Ne Γ A) →
      renNe s (renNe r n) ≡ renNe (thenR r s) n
    neComp r s (head v) = refl
    neComp r s (ncon c) = refl
    neComp r s (n · a) i = neComp r s n i · nfComp r s a i

    nfComp : ∀ {Γ Δ Θ A} (r : Ren Γ Δ) (s : Ren Δ Θ) (n : Nf Γ A) →
      renNf s (renNf r n) ≡ renNf (thenR r s) n
    nfComp r s (atom n) = cong atom (neComp r s n)
    nfComp r s (abs b) = cong abs
      (nfComp (liftR r) (liftR s) b ∙
       nfCong (thenR (liftR r) (liftR s)) (liftR (thenR r s)) (liftComp r s) b)
