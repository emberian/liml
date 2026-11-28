{-# OPTIONS --cubical --safe --guardedness #-}
module DependentIntrinsicVariable where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit.Base using (Unit; tt; Unit*; tt*)
open import Cubical.Data.Bool using (Bool; false; true; false≢true)
open import Cubical.Data.Empty using (⊥)
import DependentInterfaceSyntax
import DependentInterfaceNormalization
import PureLambdaNormal as L

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module S = DependentInterfaceSyntax.Language K T Answers
  open S using (module I)

  -- At key arity the only primitive formation is Name. At and weakening
  -- can specialize the world, but always retain an inhabitant at every key.
  every-key : ∀ {Γ} {Ω : I.Context Γ} {A : I.Family Ω L.key} →
    S.Form Ω A → (γ : I.World Ω) (k : K) → A γ k
  every-key S.name _ _ = tt*
  every-key (S.weaken-form A B) (γ , _ , _) k = every-key A γ k
  every-key (S.at-form {x = t , h} B d) γ k = every-key B (γ , I.D.eval t _ , h γ) k

  head-scope : ∀ {Γ a} → L.Var Γ a → I.Context Γ → Type ℓ
  head-scope (L.vs v) Ω = Unit*
  head-scope {a = L.key} L.vz Ω =
    I.World Ω → (k : K) → Σ[ δ ∈ I.World Ω ] I.env Ω δ L.vz ≡ k
  head-scope {a = L.ticket} L.vz Ω = Unit*
  head-scope {a = _ L.⊗ _} L.vz Ω = Unit*
  head-scope {a = _ L.⇒ _} L.vz Ω = Unit*

  variable-scope : ∀ {Γ a} (Ω : I.Context Γ) → L.Term Γ a → Type ℓ
  variable-scope Ω (L.var v) = head-scope v Ω
  variable-scope Ω (L.lam _) = Unit*
  variable-scope Ω (L.app _ _) = Unit*
  variable-scope Ω (L.pairT _ _) = Unit*
  variable-scope Ω (L.firstT _) = Unit*
  variable-scope Ω (L.secondT _) = Unit*

  private
    under-weakening : ∀ {Γ a b} (Ω : I.Context (Γ L.▻ b)) (t : L.Term Γ a) →
      variable-scope Ω (L.rename L.wk t)
    under-weakening _ (L.var v) = tt*
    under-weakening _ (L.lam _) = tt*
    under-weakening _ (L.app _ _) = tt*
    under-weakening _ (L.pairT _ _) = tt*
    under-weakening _ (L.firstT _) = tt*
    under-weakening _ (L.secondT _) = tt*

  intrinsic-scope : ∀ {Γ a} {Ω : I.Context Γ} {A : I.Family Ω a} {x} →
    S.Expr Ω A x → variable-scope Ω (fst x)
  intrinsic-scope (S.top {a = L.key} A) (γ , _ , _) k = (γ , k , every-key A γ k) , refl
  intrinsic-scope (S.top {a = L.ticket} A) = tt*
  intrinsic-scope (S.top {a = _ L.⊗ _} A) = tt*
  intrinsic-scope (S.top {a = _ L.⇒ _} A) = tt*
  intrinsic-scope (S.wk {x = x} B e) = under-weakening _ (fst x)
  intrinsic-scope (S.lam A e) = tt*
  intrinsic-scope (S.app B f x) = tt*
  intrinsic-scope (S.pair B x y) = tt*
  intrinsic-scope (S.first A p) = tt*
  intrinsic-scope (S.second A B p) = tt*

module Pinned where
  module M = Model Bool Unit (λ _ _ → Unit)
  open M.S using (module I)
  private module N = DependentInterfaceNormalization.Model Bool Unit

  empty-env : I.D.Env L.∅
  empty-env ()

  -- The ambient host offers precisely one world. Its only key variable
  -- is pinned to false, while a newly authored Name binder accepts both keys.
  pinned : I.Context (L.∅ L.▻ L.key)
  pinned = I.context Unit (λ _ → I.D.extend empty-env false)

  module Out = N.At pinned (M.S.Name pinned)

  certified : Out.Normal
  certified = L.atomK (L.head L.vz) , λ _ → tt*

  incompatible : M.S.Expr pinned (M.S.Name pinned) (Out.emit certified) → ⊥
  incompatible e = false≢true (snd (M.intrinsic-scope e tt true))

