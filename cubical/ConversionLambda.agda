{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionLambda where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Unit.Base using (Unit*)

-- Ground sorts and their primitive code can vary along paths. No
-- equality decision or truncation is required at either boundary.
module Over {ℓ} (Base : Type ℓ) where
  infixr 20 _⇒_
  infixl 7 _▻_
  data Sort : Type ℓ where
    ground : Base → Sort
    _⇒_ : Sort → Sort → Sort

  data Ctx : Type ℓ where
    ε : Ctx
    _▻_ : Ctx → Sort → Ctx

  data Var : Ctx → Sort → Type ℓ where
    top : ∀ {Γ A} → Var (Γ ▻ A) A
    pop : ∀ {Γ A B} → Var Γ A → Var (Γ ▻ B) A

  pattern ∅ = ε
  pattern vz = top
  pattern vs x = pop x

  -- Eliminate a variable in an extended context without assuming that
  -- the types in its telescope have discrete equality. Splitting first
  -- on an unrestricted variable lets Cubical Agda compute on transports.
  private
    Cases : ∀ q {Γ A} → Var Γ A → Type (ℓ-max ℓ (ℓ-suc q))
    Cases q {ε} v = Unit*
    Cases q {Γ ▻ A} v =
      (F : ∀ {C} → Var (Γ ▻ A) C → Type q) →
      F top → (∀ {C} (w : Var Γ C) → F (pop w)) → F v

    inspect : ∀ q {Γ A} (v : Var Γ A) → Cases q v
    inspect q top F here rest = here
    inspect q (pop w) F here rest = rest w

  splitVar : ∀ {q Γ A} (F : ∀ {C} → Var (Γ ▻ A) C → Type q) →
             F top → (∀ {C} (w : Var Γ C) → F (pop w)) → ∀ {C} (v : Var (Γ ▻ A) C) → F v
  splitVar {q} F here rest v = inspect q v F here rest

  module Language (Constant : Sort → Type ℓ) where
    infixl 10 _·_
    infix 4 _≈_

    data Term (Γ : Ctx) : Sort → Type ℓ where
      var : ∀ {A} → Var Γ A → Term Γ A
      con : ∀ {A} → Constant A → Term Γ A
      lam : ∀ {A B} → Term (Γ ▻ A) B → Term Γ (A ⇒ B)
      app : ∀ {A B} → Term Γ (A ⇒ B) → Term Γ A → Term Γ B

    Ren : Ctx → Ctx → Type ℓ
    Ren Γ Δ = ∀ {A} → Var Γ A → Var Δ A

    idR : ∀ {Γ} → Ren Γ Γ
    idR v = v

    wk : ∀ {Γ A} → Ren Γ (Γ ▻ A)
    wk = vs

    thenR : ∀ {Γ Δ Θ} → Ren Γ Δ → Ren Δ Θ → Ren Γ Θ
    thenR r s v = s (r v)

    liftR : ∀ {Γ Δ A} → Ren Γ Δ → Ren (Γ ▻ A) (Δ ▻ A)
    liftR {Δ = Δ} {A} r = splitVar (λ {C} _ → Var (Δ ▻ A) C) top (λ v → pop (r v))

    rename : ∀ {Γ Δ A} → Ren Γ Δ → Term Γ A → Term Δ A
    rename r (var v) = var (r v)
    rename r (con k) = con k
    rename r (lam b) = lam (rename (liftR r) b)
    rename r (app f a) = app (rename r f) (rename r a)

    Sub : Ctx → Ctx → Type ℓ
    Sub Γ Δ = ∀ {A} → Var Γ A → Term Δ A

    idS : ∀ {Γ} → Sub Γ Γ
    idS = var

    extendS : ∀ {Γ Δ A} → Sub Γ Δ → Term Δ A → Sub (Γ ▻ A) Δ
    extendS {Δ = Δ} θ a = splitVar (λ {C} _ → Term Δ C) a θ

    single : ∀ {Γ A} → Term Γ A → Sub (Γ ▻ A) Γ
    single = extendS idS

    liftS : ∀ {Γ Δ A} → Sub Γ Δ → Sub (Γ ▻ A) (Δ ▻ A)
    liftS {Δ = Δ} {A} θ = splitVar (λ {C} _ → Term (Δ ▻ A) C) (var top) (λ v → rename wk (θ v))

    substT : ∀ {Γ Δ A} → Sub Γ Δ → Term Γ A → Term Δ A
    substT θ (var v) = θ v
    substT θ (con k) = con k
    substT θ (lam b) = lam (substT (liftS θ) b)
    substT θ (app f a) = app (substT θ f) (substT θ a)

    data _≈_ {Γ : Ctx} : ∀ {A} → Term Γ A → Term Γ A → Type ℓ where
      eq-refl : ∀ {A} {t : Term Γ A} → t ≈ t
      eq-sym : ∀ {A} {t u : Term Γ A} → t ≈ u → u ≈ t
      eq-trans : ∀ {A} {t u v : Term Γ A} → t ≈ u → u ≈ v → t ≈ v
      eq-lam : ∀ {A B} {b d : Term (Γ ▻ A) B} → b ≈ d → lam b ≈ lam d
      eq-app : ∀ {A B} {f h : Term Γ (A ⇒ B)} {a b : Term Γ A} → f ≈ h → a ≈ b → app f a ≈ app h b
      eq-beta : ∀ {A B} (b : Term (Γ ▻ A) B) (a : Term Γ A) → app (lam b) a ≈ substT (single a) b
      eq-eta : ∀ {A B} (f : Term Γ (A ⇒ B)) → f ≈ lam (app (rename wk f) (var vz))

    mutual
      data Ne (Γ : Ctx) : Sort → Type ℓ where
        head : ∀ {A} → Var Γ A → Ne Γ A
        ncon : ∀ {A} → Constant A → Ne Γ A
        _·_ : ∀ {A B} → Ne Γ (A ⇒ B) → Nf Γ A → Ne Γ B

      data Nf (Γ : Ctx) : Sort → Type ℓ where
        atom : ∀ {b} → Ne Γ (ground b) → Nf Γ (ground b)
        abs : ∀ {A B} → Nf (Γ ▻ A) B → Nf Γ (A ⇒ B)

    mutual
      renNe : ∀ {Γ Δ A} → Ren Γ Δ → Ne Γ A → Ne Δ A
      renNe r (head v) = head (r v)
      renNe r (ncon k) = ncon k
      renNe r (n · a) = renNe r n · renNf r a

      renNf : ∀ {Γ Δ A} → Ren Γ Δ → Nf Γ A → Nf Δ A
      renNf r (atom n) = atom (renNe r n)
      renNf r (abs b) = abs (renNf (liftR r) b)

    mutual
      embedNe : ∀ {Γ A} → Ne Γ A → Term Γ A
      embedNe (head v) = var v
      embedNe (ncon k) = con k
      embedNe (n · a) = app (embedNe n) (embed a)

      embed : ∀ {Γ A} → Nf Γ A → Term Γ A
      embed (atom n) = embedNe n
      embed (abs b) = lam (embed b)
