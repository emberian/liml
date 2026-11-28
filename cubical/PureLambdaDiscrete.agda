{-# OPTIONS --cubical --safe --guardedness #-}
module PureLambdaDiscrete where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.Nat using (ℕ; zero; suc; discreteℕ; znots; snotz; predℕ)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary using (Dec; yes; no; Discrete; Discrete→isSet)
open import PureLambdaSyntax

private
  TyCode : Ty → Ty → Type
  TyCode key key = Unit
  TyCode ticket ticket = Unit
  TyCode (A ⇒ B) (C ⇒ D) = TyCode A C × TyCode B D
  TyCode (A ⊗ B) (C ⊗ D) = TyCode A C × TyCode B D
  TyCode _ _ = ⊥

  codeId : (A : Ty) → TyCode A A
  codeId key = tt
  codeId ticket = tt
  codeId (A ⇒ B) = codeId A , codeId B
  codeId (A ⊗ B) = codeId A , codeId B

  codePath : (A B : Ty) → TyCode A B → A ≡ B
  codePath key key _ = refl
  codePath ticket ticket _ = refl
  codePath (A ⇒ B) (C ⇒ D) (p , q) i = codePath A C p i ⇒ codePath B D q i
  codePath (A ⊗ B) (C ⊗ D) (p , q) i = codePath A C p i ⊗ codePath B D q i

  both : ∀ {P Q : Type} → Dec P → Dec Q → Dec (P × Q)
  both (yes p) (yes q) = yes (p , q)
  both (no f) _ = no (λ pair → f (fst pair))
  both _ (no f) = no (λ pair → f (snd pair))

  decideCode : (A B : Ty) → Dec (TyCode A B)
  decideCode key key = yes tt
  decideCode key ticket = no (λ x → x)
  decideCode key (_ ⇒ _) = no (λ x → x)
  decideCode key (_ ⊗ _) = no (λ x → x)
  decideCode ticket key = no (λ x → x)
  decideCode ticket ticket = yes tt
  decideCode ticket (_ ⇒ _) = no (λ x → x)
  decideCode ticket (_ ⊗ _) = no (λ x → x)
  decideCode (_ ⇒ _) key = no (λ x → x)
  decideCode (_ ⇒ _) ticket = no (λ x → x)
  decideCode (A ⇒ B) (C ⇒ D) = both (decideCode A C) (decideCode B D)
  decideCode (_ ⇒ _) (_ ⊗ _) = no (λ x → x)
  decideCode (_ ⊗ _) key = no (λ x → x)
  decideCode (_ ⊗ _) ticket = no (λ x → x)
  decideCode (_ ⊗ _) (_ ⇒ _) = no (λ x → x)
  decideCode (A ⊗ B) (C ⊗ D) = both (decideCode A C) (decideCode B D)

tyDiscrete : Discrete Ty
tyDiscrete A B with decideCode A B
... | yes c = yes (codePath A B c)
... | no f = no (λ p → f (subst (TyCode A) p (codeId A)))

tySet : isSet Ty
tySet = Discrete→isSet tyDiscrete

varIndex : ∀ {Γ A} → Var Γ A → ℕ
varIndex vz = zero
varIndex (vs v) = suc (varIndex v)

-- Position determines both the type and the variable at that position.
-- Keeping the dependent pair lets this lemma compare differently typed heads.
sameIndex : ∀ {Γ A B} (v : Var Γ A) (w : Var Γ B) → varIndex v ≡ varIndex w →
  _≡_ {A = Σ Ty (Var Γ)} (A , v) (B , w)
sameIndex vz vz eq = refl
sameIndex vz (vs w) eq = Empty.rec (znots eq)
sameIndex (vs v) vz eq = Empty.rec (snotz eq)
sameIndex (vs v) (vs w) eq = cong (λ z → fst z , vs (snd z))
  (sameIndex v w (cong predℕ eq))

varHDiscrete : ∀ {Γ A B} (v : Var Γ A) (w : Var Γ B) →
  Dec (_≡_ {A = Σ Ty (Var Γ)} (A , v) (B , w))
varHDiscrete v w with discreteℕ (varIndex v) (varIndex w)
... | yes p = yes (sameIndex v w p)
... | no f = no (λ p → f (cong (λ z → varIndex (snd z)) p))

varIndex-inj : ∀ {Γ A} {v w : Var Γ A} → varIndex v ≡ varIndex w → v ≡ w
varIndex-inj {Γ} {A} {v} {w} eq =
  let path = sameIndex v w eq in
  subst (λ loop → PathP (λ i → Var Γ (loop i)) v w)
        (tySet A A (cong fst path) refl) (cong snd path)

varDiscrete : ∀ {Γ A} → Discrete (Var Γ A)
varDiscrete v w with discreteℕ (varIndex v) (varIndex w)
... | yes p = yes (varIndex-inj p)
... | no f = no (λ p → f (cong varIndex p))
