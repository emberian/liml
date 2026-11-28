{-# OPTIONS --cubical --safe --guardedness #-}
module DependentIntrinsicSignature where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit.Base using (Unit*)
import DependentIntrinsicReadback as Read
import DependentInterfaceNormalization as Norm
import DependentIntrinsicNeutral
import DependentInterfaceSyntax
import DependentInterface
import DependentIntrinsicHereditaryEta
import PureLambdaNormal as L

-- A Reply can mention a name in scope or a key field of a bound packet.
data Field : L.Ty → Type where
  here : Field L.key
  left : ∀ {a b} → Field a → Field (a L.⊗ b)
  right : ∀ {a b} → Field b → Field (a L.⊗ b)

data Keys (X : Type) : L.Ty → Type where
  old : ∀ {a} → X → Keys X a
  field-key : ∀ {a} → Field a → Keys X a

pattern bound = field-key here

data Sig (X : Type) : L.Ty → Type where
  name : Sig X L.key
  reply : X → Sig X L.ticket
  pi : ∀ {a b} → Sig X a → Sig (Keys X a) b → Sig X (a L.⇒ b)
  sigma : ∀ {a b} → Sig X a → Sig (Keys X a) b → Sig X (a L.⊗ b)

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module H = DependentIntrinsicHereditaryEta.Model K T Answers using (Structure; key; ticket; pi; sigma; reify; reify-variable)
  private
    module V = DependentIntrinsicNeutral.Model.At
    module S = DependentInterfaceSyntax.Language K T Answers using (Name; Form; Expr; name; top; wk; reply; pi; sigma; first; second)
    module I = DependentInterface.Model K T using (Context; World; Family; Typed; extend; weaken-term; weaken; newest; env; first; second)
    module D = DependentInterface.Model.D K T using (Val; eval; extend; rename-eval; sound)

  project : ∀ {a} → Field a → D.Val a → K
  project here x = x
  project (left k) p = project k (fst p)
  project (right k) p = project k (snd p)

  bind-keys : ∀ {X a} → (X → K) → D.Val a → Keys X a → K
  bind-keys ρ x (old k) = ρ k
  bind-keys ρ x (field-key f) = project f x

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

  module Binder {Γ X a} (Ω : I.Context Γ) (C : Sig X a) (ρ : I.World Ω → X → K) where
    A = Fam Ω C ρ
    Under = I.extend Ω A
    keys = binder-keys Ω C ρ

  mutual
    forms : ∀ {Γ X a} (C : Sig X a) (Ω : I.Context Γ) (ρ : I.World Ω → X → K) →
      Scope Ω ρ → S.Form Ω (Fam Ω C ρ)
    forms name Ω ρ η = S.name
    forms (reply k) Ω ρ η = subst (S.Form Ω) (λ i γ y → Answers (exact (η k) γ i) y)
      (S.reply (expression (η k)))
    forms (pi C E) Ω ρ η = S.pi dA (forms E U.Under U.keys (binder-scope Ω C ρ dA η))
      where
      module U = Binder Ω C ρ
      dA = forms C Ω ρ η
    forms (sigma C E) Ω ρ η = S.sigma dA (forms E U.Under U.keys (binder-scope Ω C ρ dA η))
      where
      module U = Binder Ω C ρ
      dA = forms C Ω ρ η

    -- Reconstruct a name by applying the ordinary dependent eliminators to
    -- an authored packet. The right field has the family selected by its left
    -- value and witness, even when more projections follow.
    key-field : ∀ {Γ X a} (C : Sig X a) (Ω : I.Context Γ) (ρ : I.World Ω → X → K)
      (η : Scope Ω ρ) {x} → S.Expr Ω (Fam Ω C ρ) x → (k : Field a) →
      Seen Ω (λ γ → project k (D.eval (fst x) (I.env Ω γ)))
    key-field name Ω ρ η {x} d here = seen x d (λ _ → refl)
    key-field (sigma C E) Ω ρ η d (left k) = key-field C Ω ρ η
      (S.first {Ω = Ω} {A = U.A} {B = Fam U.Under E U.keys} (forms C Ω ρ η) d) k
      where module U = Binder Ω C ρ
    key-field (sigma C E) Ω ρ η {x} d (right k) =
      key-field E Ω ρ′ (expr-scope Ω C ρ η first-d) (S.second {Ω = Ω} {A = U.A} {B = B} dA dB d) k
      where
      module U = Binder Ω C ρ
      B = Fam U.Under E U.keys
      dA = forms C Ω ρ η
      dB = forms E U.Under U.keys (binder-scope Ω C ρ dA η)
      first-d = S.first {Ω = Ω} {A = U.A} {B = B} dA d
      ρ′ = λ γ → bind-keys (ρ γ) (fst (D.eval (fst x) (I.env Ω γ)))

    expr-scope : ∀ {Γ X a} (Ω : I.Context Γ) (C : Sig X a) (ρ : I.World Ω → X → K)
      (η : Scope Ω ρ) {x} → S.Expr Ω (Fam Ω C ρ) x →
      Scope Ω (λ γ → bind-keys (ρ γ) (D.eval (fst x) (I.env Ω γ)))
    expr-scope Ω C ρ η d (old k) = η k
    expr-scope Ω C ρ η d (field-key f) = key-field C Ω ρ η d f

    binder-scope : ∀ {Γ X a} (Ω : I.Context Γ) (C : Sig X a) (ρ : I.World Ω → X → K) →
      S.Form Ω (Fam Ω C ρ) → Scope Ω ρ → Scope (I.extend Ω (Fam Ω C ρ)) (binder-keys Ω C ρ)
    binder-scope Ω C ρ dC η = expr-scope U.Under C (λ w → ρ (fst w))
      (weak-scope Ω U.A ρ dC η) (S.top {Ω = Ω} dC)
      where module U = Binder Ω C ρ

  instantiated : ∀ {Γ X a} (Ω : I.Context Γ) (C : Sig X a) (ρ : I.World Ω → X → K)
    (η : Scope Ω ρ) {x} → V.Neutral K T Answers Ω (Fam Ω C ρ) x →
    Scope Ω (λ γ → bind-keys (ρ γ) (D.eval (fst x) (I.env Ω γ)))
  instantiated Ω C ρ η n (old k) = η k
  instantiated Ω C ρ η (V.spine n h d (e , p)) (field-key f) =
    seen (term k) (expression k) (λ γ → exact k γ ∙ cong (project f) (sym (D.sound e (I.env Ω γ))))
    where k = key-field C Ω ρ η d f

  structures : ∀ {Γ X a} (C : Sig X a) (Ω : I.Context Γ) (ρ : I.World Ω → X → K) →
    Scope Ω ρ → H.Structure Ω (Fam Ω C ρ)
  structures name Ω ρ η = H.key
  structures (reply _) Ω ρ η = H.ticket
  structures (pi C E) Ω ρ η = H.pi dA dB↑
    (structures C U.Under ρ′ η′) (structures E U.Under U.keys (binder-scope Ω C ρ dA η))
    where
    module U = Binder Ω C ρ
    dA = forms C Ω ρ η
    ρ′ = λ (w : I.World U.Under) → ρ (fst w)
    η′ = weak-scope Ω U.A ρ dA η
    module U₂ = Binder U.Under C ρ′
    dB↑ = forms E U₂.Under U₂.keys (binder-scope U.Under C ρ′ (forms C U.Under ρ′ η′) η′)
  structures {X = X} (sigma {a} C E) Ω ρ η = H.sigma dA dB (structures C Ω ρ η)
    (λ {x} n → structures E Ω (λ γ → bind-keys (ρ γ) (D.eval (fst x) (I.env Ω γ))) (instantiated Ω C ρ η n))
    where
    module U = Binder Ω C ρ
    dA = forms C Ω ρ η
    dB = forms E U.Under U.keys (binder-scope Ω C ρ dA η)

  module Readback {Γ X a} (C : Sig X a) (Ω : I.Context Γ) (ρ : I.World Ω → X → K) (η : Scope Ω ρ) where
    private
      module U = Binder Ω C ρ
      module O = Norm.Model.At K T Ω U.A using (emit; normalize)
      module O′ = Norm.Model.At K T U.Under (I.weaken {Ω = Ω} {A = U.A} U.A) using (emit; normalize)
      dA = forms C Ω ρ η

    neutral : ∀ {x} → V.Neutral K T Answers Ω U.A x → S.Expr Ω U.A (O.emit (O.normalize x))
    neutral {x} n = Read.Model.At.readback K T Answers Ω U.A {x = x} (H.reify (structures C Ω ρ η) n)

    newest : S.Expr U.Under (I.weaken {Ω = Ω} {A = U.A} U.A)
      (O′.emit (O′.normalize (I.newest {Ω = Ω} U.A)))
    newest = Read.Model.At.readback K T Answers U.Under (I.weaken {Ω = Ω} {A = U.A} U.A)
      (H.reify-variable Ω U.A dA (structures C U.Under (λ w → ρ (fst w)) (weak-scope Ω U.A ρ dA η)))
