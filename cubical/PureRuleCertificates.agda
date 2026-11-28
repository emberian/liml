{-# OPTIONS --cubical --safe --guardedness #-}
module PureRuleCertificates where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
open import Cubical.HITs.PropositionalTruncation as Tr using (∥_∥₁)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
import DependentSyntax
import PureGeneratedSteps

-- Concrete derivations of primitive forward steps. Boundaries are computed
-- from the certificate, so eliminating its syntax never requires comparing
-- host types, functions, or paths for equality.
module At {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) where
  open DependentSyntax.Language X F
  module S = PureGeneratedSteps.At X F
  open S.Laws
  private variable D E G : Type ℓ

  data Certificate (G : Type ℓ) : Type (ℓ-suc ℓ) where
    cert-betaTrue : {B : Fam (Σ G (λ _ → Flag))}
                 {t : (g : G) → B (g , lift true)} {f : (g : G) → B (g , lift false)}
                 (motive : Ty (Σ G (λ _ → Flag)) B)
                 (yes : Tm G (λ g → B (g , lift true)) t)
                 (no : Tm G (λ g → B (g , lift false)) f) → Certificate G
    cert-betaFalse : {B : Fam (Σ G (λ _ → Flag))}
                 {t : (g : G) → B (g , lift true)} {f : (g : G) → B (g , lift false)}
                 (motive : Ty (Σ G (λ _ → Flag)) B)
                 (yes : Tm G (λ g → B (g , lift true)) t)
                 (no : Tm G (λ g → B (g , lift false)) f) → Certificate G
    cert-betaPi : {A : Fam G} {B : Fam (Σ G A)} {u : Section A} {b : Section B}
                (aT : Ty G A) (body : Tm (Σ G A) B b) (arg : Tm G A u) → Certificate G
    cert-betaFst : {A : Fam G} {B : Fam (Σ G A)} {u : Section A} {v : (g : G) → B (g , u g)}
                (bT : Ty (Σ G A) B) (a : Tm G A u) (b : Tm G (λ g → B (g , u g)) v) → Certificate G
    cert-betaSnd : {A : Fam G} {B : Fam (Σ G A)} {u : Section A} {v : (g : G) → B (g , u g)}
                (bT : Ty (Σ G A) B) (a : Tm G A u) (b : Tm G (λ g → B (g , u g)) v) → Certificate G
    cert-betaBox : {A : Fam D} {t : Section A} {s : G → D}
                (Γ : Con D) (body : Tm D A t) (σ : Sub G D s) → Certificate G
    cert-betaCoe : {A : Fam G} {B : Fam (Σ G A)} {a : Section A} {b : (g : G) → B (g , a g)}
                (bT : Ty (Σ G A) B) (x : Tm G A a) (v : Tm G (λ g → B (g , a g)) b) → Certificate G
    cert-instId : {A : Fam G} {a : Section A} (t : Tm G A a) → Certificate G
    cert-instComp : {A : Fam E} {a : Section A} {r : D → E} {s : G → D}
                 (t : Tm E A a) (ρ : Sub D E r) (σ : Sub G D s) → Certificate G
    cert-instTop : {A : Fam D} {s : G → D} {u : (g : G) → A (s g)} (σ : Sub G D s)
                (a : Tm G (λ g → A (s g)) u) → Certificate G
    cert-instLam : {A : Fam D} {B : Fam (Σ D A)} {s : G → D} {v : Section B}
                (aT : Ty D A) (body : Tm (Σ D A) B v) (σ : Sub G D s) → Certificate G

    underneath : {D : Type ℓ} {s : G → D} → Sub G D s → Certificate D → Certificate G

  record Boundary (G : Type ℓ) : Type (ℓ-suc ℓ) where
    constructor sides
    field
      {family} : Fam G
      {start finish} : Section family
      lhs : Tm G family start
      rhs : Tm G family finish
  open Boundary

  inspect : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v}
            → Conv G a b → Boundary G
  inspect {a = a} {b = b} _ = sides a b

  change : {s : G → D} → Sub G D s → Boundary D → Boundary G
  change σ p = sides (inst (lhs p) σ) (inst (rhs p) σ)

  boundary : Certificate G → Boundary G
  boundary (cert-betaTrue m t f) = inspect (betaTrue m t f)
  boundary (cert-betaFalse m t f) = inspect (betaFalse m t f)
  boundary (cert-betaPi aT b a) = inspect (betaPi aT b a)
  boundary (cert-betaFst bT a b) = inspect (betaFst bT a b)
  boundary (cert-betaSnd bT a b) = inspect (betaSnd bT a b)
  boundary (cert-betaBox Γ b σ) = inspect (betaBox Γ b σ)
  boundary (cert-betaCoe bT x v) = inspect (betaCoe bT x v)
  boundary (cert-instId t) = inspect (instId t)
  boundary (cert-instComp t ρ σ) = inspect (instComp t ρ σ)
  boundary (cert-instTop {A = A} σ a) = inspect (instTop {A = A} σ a)
  boundary (cert-instLam aT b σ) = inspect (instLam aT b σ)
  boundary (underneath σ c) = change σ (boundary c)

  depth : Certificate G → ℕ
  depth (underneath _ c) = suc (depth c)
  depth _ = zero

  Evidence : S.Rel (ℓ-suc ℓ)
  Evidence G a b = Σ[ r ∈ Certificate G ] (boundary r ≡ sides a b)

  certificates : S.Laws Evidence
  law-betaTrue certificates m t f = cert-betaTrue m t f , refl
  law-betaFalse certificates m t f = cert-betaFalse m t f , refl
  law-betaPi certificates aT b a = cert-betaPi aT b a , refl
  law-betaFst certificates bT a b = cert-betaFst bT a b , refl
  law-betaSnd certificates bT a b = cert-betaSnd bT a b , refl
  law-betaBox certificates Γ b σ = cert-betaBox Γ b σ , refl
  law-betaCoe certificates bT x v = cert-betaCoe bT x v , refl
  law-instId certificates t = cert-instId t , refl
  law-instComp certificates t ρ σ = cert-instComp t ρ σ , refl
  law-instTop certificates {A = A} σ a = cert-instTop {A = A} σ a , refl
  law-instLam certificates aT b σ = cert-instLam aT b σ , refl
  law-reindex certificates σ (c , line) = underneath σ c , cong (change σ) line

  issue : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} →
          S.Generated G a b → Evidence G a b
  issue h = h Evidence certificates

  replay : (c : Certificate G) → S.Generated G (lhs (boundary c)) (rhs (boundary c))
  replay (cert-betaTrue m t f) = law-betaTrue S.generate m t f
  replay (cert-betaFalse m t f) = law-betaFalse S.generate m t f
  replay (cert-betaPi aT b a) = law-betaPi S.generate aT b a
  replay (cert-betaFst bT a b) = law-betaFst S.generate bT a b
  replay (cert-betaSnd bT a b) = law-betaSnd S.generate bT a b
  replay (cert-betaBox Γ b σ) = law-betaBox S.generate Γ b σ
  replay (cert-betaCoe bT x v) = law-betaCoe S.generate bT x v
  replay (cert-instId t) = law-instId S.generate t
  replay (cert-instComp t ρ σ) = law-instComp S.generate t ρ σ
  replay (cert-instTop {A = A} σ a) = law-instTop S.generate {A = A} σ a
  replay (cert-instLam aT b σ) = law-instLam S.generate aT b σ
  replay (underneath σ c) = law-reindex S.generate σ (replay c)

  accept : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} →
           Evidence G a b → S.Generated G a b
  accept {G = G} (c , line) =
    subst (λ p → S.Generated G (lhs p) (rhs p)) line (replay c)

  -- Readback recovers the entire certificate and its boundary path,
  -- including all the indexed terms underneath each reindexing.
  issue-replay : (c : Certificate G) → issue (replay c) ≡ (c , refl)
  issue-replay (cert-betaTrue _ _ _) = refl
  issue-replay (cert-betaFalse _ _ _) = refl
  issue-replay (cert-betaPi _ _ _) = refl
  issue-replay (cert-betaFst _ _ _) = refl
  issue-replay (cert-betaSnd _ _ _) = refl
  issue-replay (cert-betaBox _ _ _) = refl
  issue-replay (cert-betaCoe _ _ _) = refl
  issue-replay (cert-instId _) = refl
  issue-replay (cert-instComp _ _ _) = refl
  issue-replay (cert-instTop _ _) = refl
  issue-replay (cert-instLam _ _ _) = refl
  issue-replay (underneath σ c) =
    cong (λ p → underneath σ (fst p) , cong (change σ) (snd p)) (issue-replay c)

  issue-accept : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v}
    (r : Evidence G a b) → issue (accept r) ≡ r
  issue-accept {G = G} (c , line) =
    J (λ target q → issue (subst P q (replay c)) ≡ (c , q))
      (cong issue (substRefl {B = P} (replay c)) ∙ issue-replay c) line
    where
    P : Boundary G → Type (ℓ-suc (ℓ-suc ℓ))
    P target = S.Generated G (lhs target) (rhs target)

  -- Classification is about existence. The certificate itself, returned by
  -- issue, retains every surrounding explicit substitution.
  exactly-finitely-generated : {A : Fam G} {u v : Section A} (a : Tm G A u) (b : Tm G A v) →
    ∥ S.Generated G a b ∥₁ ≃ ∥ Evidence G a b ∥₁
  exactly-finitely-generated a b =
    propBiimpl→Equiv Tr.isPropPropTrunc Tr.isPropPropTrunc (Tr.map issue) (Tr.map accept)
