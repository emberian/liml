{-# OPTIONS --cubical --safe --guardedness #-}
module PureLambdaNfRenaming where

open import Cubical.Foundations.Prelude
open import PureLambdaSyntax

RenEq : ∀ {Γ Δ} → Ren Γ Δ → Ren Γ Δ → Type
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
liftId vz = refl
liftId (vs v) = refl

liftComp : ∀ {Γ Δ Θ A} (r : Ren Γ Δ) (s : Ren Δ Θ) →
  RenEq {Γ ▻ A} (thenR (liftR r) (liftR s)) (liftR (thenR r s))
liftComp r s vz = refl
liftComp r s (vs v) = refl

mutual
  neId : ∀ {Γ A} (n : Ne Γ A) → renNe idR n ≡ n
  neId (head v) = refl
  neId (n · a) i = neId n i · nfId a i
  neId (firstN n) = cong firstN (neId n)
  neId (secondN n) = cong secondN (neId n)

  nfId : ∀ {Γ A} (n : Nf Γ A) → renNf idR n ≡ n
  nfId (atomK n) = cong atomK (neId n)
  nfId (atomT n) = cong atomT (neId n)
  nfId (abs b) = cong abs (nfCong (liftR idR) idR liftId b ∙ nfId b)
  nfId (pairN a b) = cong₂ pairN (nfId a) (nfId b)

mutual
  neComp : ∀ {Γ Δ Θ A} (r : Ren Γ Δ) (s : Ren Δ Θ) (n : Ne Γ A) →
    renNe s (renNe r n) ≡ renNe (thenR r s) n
  neComp r s (head v) = refl
  neComp r s (n · a) i = neComp r s n i · nfComp r s a i
  neComp r s (firstN n) = cong firstN (neComp r s n)
  neComp r s (secondN n) = cong secondN (neComp r s n)

  nfComp : ∀ {Γ Δ Θ A} (r : Ren Γ Δ) (s : Ren Δ Θ) (n : Nf Γ A) →
    renNf s (renNf r n) ≡ renNf (thenR r s) n
  nfComp r s (atomK n) = cong atomK (neComp r s n)
  nfComp r s (atomT n) = cong atomT (neComp r s n)
  nfComp r s (abs b) = cong abs
    (nfComp (liftR r) (liftR s) b ∙
     nfCong (thenR (liftR r) (liftR s)) (liftR (thenR r s)) (liftComp r s) b)
  nfComp r s (pairN a b) = cong₂ pairN (nfComp r s a) (nfComp r s b)
