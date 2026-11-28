{-# OPTIONS --cubical --safe --guardedness #-}
module DependentIntrinsicSignature where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit.Base using (Unit*)
import DependentIntrinsicNeutral
import DependentInterfaceSyntax
import DependentInterface
import DependentIntrinsicHereditaryEta
import PureLambdaNormal as L

-- A codomain may refer to any previously named key. A Name domain adds its
-- bound value to this scope. Arrows and pairs can nest to any finite depth.
data Keys (X : Type) : L.Ty → Type where
  old : ∀ {a} → X → Keys X a
  bound : Keys X L.key

data Sig (X : Type) : L.Ty → Type where
  name : Sig X L.key
  reply : X → Sig X L.ticket
  pi : ∀ {a b} → Sig X a → Sig (Keys X a) b → Sig X (a L.⇒ b)
  sigma : ∀ {a b} → Sig X a → Sig (Keys X a) b → Sig X (a L.⊗ b)

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module H = DependentIntrinsicHereditaryEta.Model K T Answers using (Structure; key; ticket; pi; sigma; reify; reify-variable)
  private
    module V = DependentIntrinsicNeutral.Model.At
    module S = DependentInterfaceSyntax.Language K T Answers using (Name; Form; Expr; name; top; wk; reply; pi; sigma)
    module I = DependentInterface.Model K T using (Context; World; Family; Typed; extend; weaken-term; newest; env)
    module D = DependentInterface.Model.D K T using (Val; eval; extend; rename-eval; sound)

  bind-keys : ∀ {X a} → (X → K) → D.Val a → Keys X a → K
  bind-keys ρ x (old k) = ρ k
  bind-keys ρ x bound = x

  Val : ∀ {X a} → Sig X a → (X → K) → D.Val a → Type ℓ
  Val name ρ x = Unit*
  Val (reply k) ρ y = Answers (ρ k) y
  Val (pi {a} A B) ρ f = (x : D.Val a) → Val A ρ x → Val B (bind-keys ρ x) (f x)
  Val (sigma A B) ρ p = Σ (Val A ρ (fst p)) λ _ → Val B (bind-keys ρ (fst p)) (snd p)

  Fam : ∀ {Γ X a} (Ω : I.Context Γ) → Sig X a → (I.World Ω → X → K) → I.Family Ω a
  Fam Ω C ρ γ = Val C (ρ γ)

  record Seen {Γ} (Ω : I.Context Γ) (k : I.World Ω → K) : Type (ℓ-suc ℓ) where
    constructor seen
    field
      term : I.Typed {Ω = Ω} (S.Name Ω)
      expression : S.Expr Ω (S.Name Ω) term
      exact : (γ : I.World Ω) → D.eval (fst term) (I.env Ω γ) ≡ k γ
  open Seen

  Scope : ∀ {Γ} {X : Type} (Ω : I.Context Γ) → (I.World Ω → X → K) → Type (ℓ-suc ℓ)
  Scope {X = X} Ω ρ = (k : X) → Seen Ω (λ γ → ρ γ k)

  weak-scope : ∀ {Γ X a} (Ω : I.Context Γ) (C : I.Family Ω a) (ρ : I.World Ω → X → K) →
    S.Form Ω C → Scope Ω ρ → Scope (I.extend Ω C) (λ w → ρ (fst w))
  weak-scope Ω C ρ dC η k = seen (I.weaken-term {Ω = Ω} {A = C} (S.Name Ω) (term (η k)))
    (S.wk dC (expression (η k))) λ { (γ , x , hx) →
      D.rename-eval L.wk (fst (term (η k))) (D.extend (I.env Ω γ) x) ∙ exact (η k) γ }

  binder-keys : ∀ {Γ X a} (Ω : I.Context Γ) (C : Sig X a) (ρ : I.World Ω → X → K) →
    I.World (I.extend Ω (Fam Ω C ρ)) → Keys X a → K
  binder-keys Ω C ρ (γ , x , hx) = bind-keys (ρ γ) x

  binder-scope : ∀ {Γ X a} (Ω : I.Context Γ) (C : Sig X a) (ρ : I.World Ω → X → K) →
    S.Form Ω (Fam Ω C ρ) → Scope Ω ρ → Scope (I.extend Ω (Fam Ω C ρ)) (binder-keys Ω C ρ)
  binder-scope Ω C ρ dC η (old k) = weak-scope Ω (Fam Ω C ρ) ρ dC η k
  binder-scope Ω name ρ dC η bound = seen (I.newest {Ω = Ω} (S.Name Ω)) (S.top S.name) (λ _ → refl)

  module Binder {Γ X a} (Ω : I.Context Γ) (C : Sig X a) (ρ : I.World Ω → X → K) where
    A = Fam Ω C ρ
    Under = I.extend Ω A
    keys = binder-keys Ω C ρ
    scope = binder-scope Ω C ρ

  forms : ∀ {Γ X a} (C : Sig X a) (Ω : I.Context Γ) (ρ : I.World Ω → X → K) →
    Scope Ω ρ → S.Form Ω (Fam Ω C ρ)
  forms name Ω ρ η = S.name
  forms (reply k) Ω ρ η = subst (S.Form Ω) (λ i γ y → Answers (exact (η k) γ i) y)
    (S.reply (expression (η k)))
  forms (pi C E) Ω ρ η = S.pi (forms C Ω ρ η) (forms E U.Under U.keys (U.scope (forms C Ω ρ η) η))
    where module U = Binder Ω C ρ
  forms (sigma C E) Ω ρ η = S.sigma (forms C Ω ρ η) (forms E U.Under U.keys (U.scope (forms C Ω ρ η) η))
    where module U = Binder Ω C ρ

  instantiated : ∀ {Γ X a} (Ω : I.Context Γ) (C : Sig X a) (ρ : I.World Ω → X → K)
    (η : Scope Ω ρ) {x} → V.Neutral K T Answers Ω (Fam Ω C ρ) x →
    Scope Ω (λ γ → bind-keys (ρ γ) (D.eval (fst x) (I.env Ω γ)))
  instantiated Ω C ρ η n (old k) = η k
  instantiated Ω name ρ η (V.spine n h d (e , p)) bound =
    seen (L.embedNe n , h) d (λ γ → sym (D.sound e (I.env Ω γ)))

  structures : ∀ {Γ X a} (C : Sig X a) (Ω : I.Context Γ) (ρ : I.World Ω → X → K) →
    Scope Ω ρ → H.Structure Ω (Fam Ω C ρ)
  structures name Ω ρ η = H.key
  structures (reply _) Ω ρ η = H.ticket
  structures (pi C E) Ω ρ η = H.pi dA dB↑
    (structures C U.Under ρ′ η′) (structures E U.Under U.keys (U.scope dA η))
    where
    module U = Binder Ω C ρ
    dA = forms C Ω ρ η
    ρ′ = λ (w : I.World U.Under) → ρ (fst w)
    η′ = weak-scope Ω U.A ρ dA η
    module U₂ = Binder U.Under C ρ′
    dB↑ = forms E U₂.Under U₂.keys (U₂.scope (forms C U.Under ρ′ η′) η′)
  structures {X = X} (sigma {a} C E) Ω ρ η = H.sigma dA dB (structures C Ω ρ η)
    (λ {x} n → structures E Ω (λ γ → bind-keys (ρ γ) (D.eval (fst x) (I.env Ω γ))) (instantiated Ω C ρ η n))
    where
    module U = Binder Ω C ρ
    dA = forms C Ω ρ η
    dB = forms E U.Under U.keys (U.scope dA η)

