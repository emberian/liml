{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeDemandGrowth where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; _∙ₑ_; invEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool using (Bool; true; false; _or_; or-comm; false≢true; true≢false; isSetBool)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; fiberProjEquiv)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeWarrants
import GenerativeWarrantSupport as Access

private
  old-in : ∀ {a} b → a ≡ true → (a or b) ≡ true
  old-in b p i = p i or b

  new-in : ∀ a {b} → b ≡ true → (a or b) ≡ true
  new-in a {b} p = or-comm a b ∙ old-in a p

  accept : ∀ {ℓ} {X : Type ℓ} (a b : Bool) → (a ≡ true → X) →
    (a ≡ false → b ≡ true → X) → (a or b) ≡ true → X
  accept true _ previous _ _ = previous refl
  accept false _ _ fresh live = fresh refl live

  old-agrees : ∀ {ℓ} {X : Type ℓ} (a b : Bool) (o : a ≡ true → X) (n : a ≡ false → b ≡ true → X)
    (p : a ≡ true) → accept a b o n (old-in b p) ≡ o p
  old-agrees true b o n p = cong o (isSetBool true true refl p)
  old-agrees false b o n p = Empty.rec (false≢true p)

  new-agrees : ∀ {ℓ} {X : Type ℓ} (a b : Bool) (o : a ≡ true → X) (n : a ≡ false → b ≡ true → X)
    (p : a ≡ false) (q : b ≡ true) → accept a b o n (new-in a q) ≡ n p q
  new-agrees true b o n p q = Empty.rec (true≢false p)
  new-agrees false b o n p q = cong₂ n (isSetBool false false refl p) (isSetBool b true (new-in false q) q)

  again : ∀ {ℓ} {X : Type ℓ} (a b : Bool) (h : (a or b) ≡ true → X) (p : (a or b) ≡ true) →
    accept a b (λ r → h (old-in b r)) (λ _ r → h (new-in a r)) p ≡ h p
  again true b h p = cong h (isSetBool true true _ p)
  again false b h p = cong h (isSetBool b true _ p)

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  open GenerativeWarrants.Model K T Answers using (module B; module D)
  open Access.Model K T Answers using (Sparse)

  module At {Γ a b} (s : G.Tel Γ) (older : L.Term Γ a) (later : L.Term Γ b) (ρ : D.Env Γ) where
    Old = Sparse s older ρ
    Together = Sparse s (L.pairT older later) ρ
    Fresh : Type ℓ
    Fresh = ∀ {c} (v : L.Var Γ c) → Access.uses older v ≡ false → Access.uses later v ≡ true →
      B.El (G.lookup s v) ρ (ρ v)

    previous : Together → Old
    previous full v p = full v (old-in (Access.uses later v) p)

    private
      split : Together → Old × Fresh
      split full = previous full , (λ v _ p → full v (new-in (Access.uses older v) p))

      join : Old × Fresh → Together
      join (o , n) v = accept (Access.uses older v) (Access.uses later v) (o v) (n v)

      recover : (z : Old × Fresh) → split (join z) ≡ z
      recover (o , n) i = (λ v p → old-agrees (Access.uses older v) (Access.uses later v) (o v) (n v) p i) ,
        (λ v p q → new-agrees (Access.uses older v) (Access.uses later v) (o v) (n v) p q i)

    combined : Together ≃ (Old × Fresh)
    combined = isoToEquiv (iso split join recover (λ z i v p → again (Access.uses older v) (Access.uses later v) (z v) p i))

    -- Activating an additional pure computation asks only for the slots
    -- its body newly demands. This fiber also retains the agreement path
    -- on the existing supplied warrants, even when their types are higher.
    extend : (saved : Old) → fiber {A = Together} {B = Old} previous saved ≃ Fresh
    extend saved = Σ-cong-equiv-fst {A = Together} {A' = Old × Fresh} {B = λ z → Path Old (fst z) saved} combined
      ∙ₑ invEquiv (fiberProjEquiv Old (λ _ → Fresh) saved)
