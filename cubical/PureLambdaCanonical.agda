{-# OPTIONS --cubical --safe --guardedness #-}
module PureLambdaCanonical where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv; compIso; invIso)
open import Cubical.Foundations.HLevels using (isPropΠ3; isOfHLevelPathP')
open import Cubical.Data.Sigma using (_×_; Σ≡Prop; prodIso)
import Cubical.HITs.SetQuotients as Q

open import PureLambdaNormal
open import PureLambdaEquations using (nf-invariant)
open import PureLambdaSoundness using (normalizes)
open import PureLambdaStability using (normal-stable)
open import PureLambdaCompare using (nfSet)
open import PureLambdaStructure using (subst-eq; rename-eq)
open import PureLambdaSubstitutions using (NSub; readSub; act; normalize-substitute; normalize-rename)

private
  variable
    Γ Δ : Ctx
    A : Ty
    ℓ : Level

-- The presented terms are an actual higher inductive set quotient. The
-- truncation says explicitly which higher data this classification forgets.
Presented : Ctx → Ty → Type
Presented Γ A = Term Γ A Q./ _≈_

canonical : Presented Γ A → Nf Γ A
canonical = Q.rec nfSet nf (λ t u → nf-invariant)

representative : Nf Γ A → Presented Γ A
representative n = Q.[ embed n ]

canonical-iso : Iso (Presented Γ A) (Nf Γ A)
canonical-iso = iso canonical representative normal-stable
  (Q.elimProp (λ z → Q.squash/ _ z) (λ t → sym (Q.eq/ t _ (normalizes t))))

canonical-equivalence : Presented Γ A ≃ Nf Γ A
canonical-equivalence = isoToEquiv canonical-iso

-- Product eta exposes both observations of any presented pair, even an
-- open pair whose raw syntax is neutral.
normal-product : ∀ {Γ A B} → Iso (Nf Γ (A ⊗ B)) (Nf Γ A × Nf Γ B)
normal-product = iso (λ { (pairN a b) → a , b }) (λ { (a , b) → pairN a b })
  (λ { (a , b) → refl }) (λ { (pairN a b) → refl })

presented-product : ∀ {Γ A B} → Presented Γ (A ⊗ B) ≃ (Presented Γ A × Presented Γ B)
presented-product = isoToEquiv
  (compIso (compIso canonical-iso normal-product) (prodIso (invIso canonical-iso) (invIso canonical-iso)))

presented-projections : ∀ {Γ A B} (t : Term Γ (A ⊗ B)) →
  fst presented-product Q.[ t ] ≡ (Q.[ firstT t ] , Q.[ secondT t ])
presented-projections t i =
  Iso.leftInv canonical-iso Q.[ firstT t ] i , Iso.leftInv canonical-iso Q.[ secondT t ] i

-- The represented class may itself have been specified by quotient
-- induction. A caller does not have to choose raw syntax for it.
class-substitute : (σ : Sub Γ Δ) → Presented Γ A → Presented Δ A
class-substitute σ = Q.rec Q.squash/ (λ t → Q.[ substT σ t ])
  (λ t u e → Q.eq/ _ _ (subst-eq σ e))

canonical-substitute : (σ : Sub Γ Δ) (z : Presented Γ A) →
  act (readSub σ) (canonical z) ≡ canonical (class-substitute σ z)
canonical-substitute σ = Q.elimProp (λ z → nfSet _ _) (normalize-substitute σ)

class-rename : (r : Ren Γ Δ) → Presented Γ A → Presented Δ A
class-rename r = Q.rec Q.squash/ (λ t → Q.[ rename r t ])
  (λ t u e → Q.eq/ _ _ (rename-eq r e))

canonical-rename : (r : Ren Γ Δ) (z : Presented Γ A) →
  canonical (class-rename r z) ≡ renNf r (canonical z)
canonical-rename r = Q.elimProp (λ z → nfSet _ _) (normalize-rename r)

-- Dependent observations over canonical open terms can be specified on raw
-- terms. A method transports along the path of normal forms computed from
-- each supplied object-language conversion, including under binders.
module Elimination {Γ A ℓ} (P : Nf Γ A → Type ℓ) (fibers : (n : Nf Γ A) → isSet (P n)) where
  Method : Type ℓ
  Method = (t : Term Γ A) → P (nf t)

  Coherent : Method → Type ℓ
  Coherent m = (t u : Term Γ A) (e : t ≈ u) →
    PathP (λ i → P (nf-invariant e i)) (m t) (m u)

  coherent-prop : (m : Method) → isProp (Coherent m)
  coherent-prop m = isPropΠ3 λ t u e → isOfHLevelPathP' 1 (fibers (nf u)) (m t) (m u)

  Methods : Type ℓ
  Methods = Σ Method Coherent

  restrict : ((n : Nf Γ A) → P n) → Methods
  restrict f = (λ t → f (nf t)) , λ t u e i → f (nf-invariant e i)

  interpret : Methods → (n : Nf Γ A) → P n
  interpret d n = subst P (normal-stable n) (fst d (embed n))

  computes : (d : Methods) (t : Term Γ A) → interpret d (nf t) ≡ fst d t
  computes (m , c) t =
    cong (λ p → subst P p (m (embed (nf t))))
      (nfSet _ _ (normal-stable (nf t)) (sym (nf-invariant (normalizes t)))) ∙
    fromPathP (λ i → c t (embed (nf t)) (normalizes t) (~ i))

  section-equivalence : ((n : Nf Γ A) → P n) ≃ Methods
  section-equivalence = isoToEquiv (iso restrict interpret
    (λ d → Σ≡Prop coherent-prop (funExt (computes d)))
    (λ f → funExt (λ n → fromPathP (λ i → f (normal-stable n i)))))
