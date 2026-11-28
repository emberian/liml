{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeHeadWarrants where

open import Cubical.Foundations.Prelude
import PureLambdaSyntax as L
open import GenerativeTelescope using (Ty; Tel; lookup; snoc; pi; sigma; atTy; Form; Has; _≅_)
import GenerativeTelescope as G
import GenerativeTelescopeActions as C
import PureLambdaDenotation
import GenerativeEmbedding
import GenerativeWarrants
import GenerativeConversionCoherence
import GenerativeWarrantRelation

-- The head retains the original typing derivations of every child.
-- Outer family conversions can then be inspected independently.
data Head {Γ : L.Ctx} (s : Tel Γ) : ∀ {a} → Ty Γ a → L.Term Γ a → Type where
  varH : ∀ {a} (v : L.Var Γ a) → Head s (lookup s v) (L.var v)
  lamH : ∀ {a b} {A : Ty Γ a} {B : Ty (Γ L.▻ a) b} {t} →
    Form s A → Has (snoc s A) B t → Head s (pi A B) (L.lam t)
  appH : ∀ {a b} {A : Ty Γ a} {B : Ty (Γ L.▻ a) b} {f x} →
    Form (snoc s A) B → Has s (pi A B) f → Has s A x → Head s (atTy B x) (L.app f x)
  pairH : ∀ {a b} {A : Ty Γ a} {B : Ty (Γ L.▻ a) b} {x y} →
    Form (snoc s A) B → Has s A x → Has s (atTy B x) y → Head s (sigma A B) (L.pairT x y)
  firstH : ∀ {a b} {A : Ty Γ a} {B : Ty (Γ L.▻ a) b} {p} →
    Form s A → Has s (sigma A B) p → Head s A (L.firstT p)
  secondH : ∀ {a b} {A : Ty Γ a} {B : Ty (Γ L.▻ a) b} {p} →
    Form s A → Form (snoc s A) B → Has s (sigma A B) p → Head s (atTy B (L.firstT p)) (L.secondT p)

asHas : ∀ {Γ a} {s : Tel Γ} {A : Ty Γ a} {t} → Head s A t → Has s A t
asHas (varH v) = G.var v
asHas (lamH A t) = G.lam A t
asHas (appH B f x) = G.app B f x
asHas (pairH B x y) = G.pair B x y
asHas (firstH A p) = G.first A p
asHas (secondH A B p) = G.second A B p

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  open PureLambdaDenotation.Model Key Ticket using (Env; eval)
  open GenerativeEmbedding.Model Key Ticket Answers using (convert-family)
  open GenerativeWarrants.Model Key Ticket Answers using (WEnv; evalW)
  open GenerativeConversionCoherence.Model Key Ticket Answers using (unit)
  open GenerativeWarrantRelation.Model.At Key Ticket Answers using (chain)

  record View {Γ a} {s : Tel Γ} {A : Ty Γ a} {t} (h : Has s A t) : Type ℓ where
    constructor view
    field
      base : Ty Γ a
      head : Head s base t
      cast : base ≅ A
      sound : (ρ : Env Γ) (η : WEnv s ρ) →
        PathP (λ i → convert-family cast ρ (eval t ρ) i) (evalW (asHas head) ρ η) (evalW h ρ η)

  private
    bare : ∀ {Γ a} {s : Tel Γ} {A : Ty Γ a} {t} (h : Head s A t) → View (asHas h)
    bare {A = A} {t} h = view A h (C.eq-refl A) λ ρ η →
      subst (λ p → PathP (λ i → p i) (evalW (asHas h) ρ η) (evalW (asHas h) ρ η))
        (sym (unit A ρ (eval t ρ))) refl

  peel : ∀ {Γ a} {s : Tel Γ} {A : Ty Γ a} {t} (h : Has s A t) → View h
  peel (G.var v) = bare (varH v)
  peel (G.lam A t) = bare (lamH A t)
  peel (G.app B f x) = bare (appH B f x)
  peel (G.pair B x y) = bare (pairH B x y)
  peel (G.first A p) = bare (firstH A p)
  peel (G.second A B p) = bare (secondH A B p)
  peel {t = t} (G.conv e F h) with peel h
  ... | view A hd f pay = view A hd (C.eq-trans f e) λ ρ η →
    chain ρ (eval t ρ) f e (pay ρ η) (transport-filler (convert-family e ρ (eval t ρ)) (evalW h ρ η))
