{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeWarrantDebt where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_; fiber; _∙ₑ_; invEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool using (Bool; true; false; false≢true; true≢false; isSetBool)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; fiberProjEquiv)
import PureLambdaNormal as L
import GenerativeTelescope as G
import GenerativeWarrantSupport as Access
import GenerativeWarrants

private
  pick : ∀ {ℓ} {A : Type ℓ} (b : Bool) → (b ≡ true → A) → (b ≡ false → A) → A
  pick true read _ = read refl
  pick false _ held = held refl

  stable : ∀ {ℓ} {A : Type ℓ} (b : Bool) (v : A) → pick b (λ _ → v) (λ _ → v) ≡ v
  stable true v = refl
  stable false v = refl

  picked : ∀ {ℓ} {A : Type ℓ} (b : Bool) (read : b ≡ true → A) (held : b ≡ false → A) (p : b ≡ true) →
    pick b read held ≡ read p
  picked true read _ p = cong read (isSetBool true true refl p)
  picked false _ _ p = Empty.rec (false≢true p)

  held-at : ∀ {ℓ} {A : Type ℓ} (b : Bool) (read : b ≡ true → A) (held : b ≡ false → A) (p : b ≡ false) →
    pick b read held ≡ held p
  held-at true _ _ p = Empty.rec (true≢false p)
  held-at false _ held p = cong held (isSetBool false false refl p)

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  open GenerativeWarrants.Model K T Answers using (module B; module D; WEnv)
  open Access.Model K T Answers using (Sparse; restrict)

  module At {Γ a} (s : G.Tel Γ) (t : L.Term Γ a) (ρ : D.Env Γ) where
    Kept = Sparse s t ρ

    -- Exact remaining obligations for admitting a complete receipt:
    -- each omitted position still owes its own proof at its actual value.
    Owed : Type ℓ
    Owed = ∀ {b} (v : L.Var Γ b) → Access.uses t v ≡ false → B.El (G.lookup s v) ρ (ρ v)

    private
      split : WEnv s ρ → Kept × Owed
      split h = restrict {s = s} t h , λ v _ → h v

      join : Kept × Owed → WEnv s ρ
      join (paid , owe) v = pick (Access.uses t v) (paid v) (owe v)

      restore : (x : Kept × Owed) → split (join x) ≡ x
      restore (read , debt) i =
        (λ v p → picked (Access.uses t v) (read v) (debt v) p i) ,
        (λ v p → held-at (Access.uses t v) (read v) (debt v) p i)

    ledger : WEnv s ρ ≃ (Kept × Owed)
    ledger = isoToEquiv (iso split join restore (λ h i v → stable (Access.uses t v) (h v) i))

    -- Keep both the recovered full dictionary and its path of agreement
    -- with the installed warrants. No set truncation of a receipt occurs.
    completion : (paid : Kept) → fiber {B = Kept} (restrict {s = s} t {ρ}) paid ≃ Owed
    completion paid = Σ-cong-equiv-fst {A = WEnv s ρ} {A' = Kept × Owed} {B = λ z → Path Kept (fst z) paid} ledger
      ∙ₑ invEquiv (fiberProjEquiv Kept (λ _ → Owed) paid)
