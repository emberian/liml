{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherArchivePortalEmbedding where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; domIso; codomainIso; compIso)
open import Cubical.Data.Unit.Base using (tt*)
import ConversionLambda
import ConversionLambdaInterpretation

-- A recipient's existing language embeds by naming its ground sorts and
-- constants in the joint signature. Programs stay syntax under binders.
module Between {s t} (Source : Type s) (Target : Type t) (name : Source → Target) where
  module L = ConversionLambda.Over Source
  module R = ConversionLambda.Over Target

  sort : L.Sort → R.Sort
  sort (L.ground b) = R.ground (name b)
  sort (A L.⇒ B) = sort A R.⇒ sort B

  ctx : L.Ctx → R.Ctx
  ctx L.ε = R.ε
  ctx (Γ L.▻ A) = ctx Γ R.▻ sort A

  var : ∀ {Γ A} → L.Var Γ A → R.Var (ctx Γ) (sort A)
  var L.top = R.top
  var (L.pop v) = R.pop (var v)

  module Syntax (C : L.Sort → Type s) (D : R.Sort → Type t)
                (code : ∀ {A} → C A → D (sort A)) where
    module S = L.Language C
    module T = R.Language D

    term : ∀ {Γ A} → S.Term Γ A → T.Term (ctx Γ) (sort A)
    term (S.var v) = T.var (var v)
    term (S.con c) = T.con (code c)
    term (S.lam b) = T.lam (term b)
    term (S.app f a) = T.app (term f) (term a)

  module Values (C : L.Sort → Type s) (D : R.Sort → Type t)
                {u v} (F : Source → Type u) (G : Target → Type v)
                (baseIso : (b : Source) → Iso (F b) (G (name b))) where
    module S = ConversionLambdaInterpretation.For Source C
    module T = ConversionLambdaInterpretation.For Target D

    valueIso : (A : L.Sort) → Iso (S.Val F A) (T.Val G (sort A))
    valueIso (L.ground b) = baseIso b
    valueIso (A L.⇒ B) = compIso (domIso (valueIso A)) (codomainIso (valueIso B))

    up : ∀ A → S.Val F A → T.Val G (sort A)
    up A = Iso.fun (valueIso A)

    down : ∀ A → T.Val G (sort A) → S.Val F A
    down A = Iso.inv (valueIso A)

    env : ∀ Γ → S.Env F Γ → T.Env G (ctx Γ)
    env L.ε ρ = tt*
    env (Γ L.▻ A) (ρ , x) = env Γ ρ , up A x

    private
      lookup : ∀ {Γ A} (x : L.Var Γ A) (ρ : S.Env F Γ) →
        up A (S.lookup F x ρ) ≡ T.lookup G (var x) (env Γ ρ)
      lookup L.top ρ = refl
      lookup (L.pop x) ρ = lookup x (fst ρ)

    -- A target may interpret extra operations on completely different
    -- types. Only the image of the source primitives occurs in this law.
    module _ (code : ∀ {A} → C A → D (sort A))
             (source : ∀ {A} → C A → S.Val F A)
             (target : ∀ {A} → D A → T.Val G A)
             (constant-path : ∀ {A} (c : C A) → up A (source c) ≡ target (code c)) where
      private
        module E = Syntax C D code
        module From = S.Model F source
        module To = T.Model G target

      exact : ∀ {Γ A} (p : E.S.Term Γ A) (ρ : S.Env F Γ) →
        up A (From.eval p ρ) ≡ To.eval (E.term p) (env Γ ρ)
      exact (E.S.var x) ρ = lookup x ρ
      exact (E.S.con c) ρ = constant-path c
      exact {Γ} (E.S.lam {A} b) ρ = funExt λ y →
        exact b (ρ , down A y)
        ∙ cong (λ z → To.eval (E.term b) (env Γ ρ , z)) (Iso.rightInv (valueIso A) y)
      exact (E.S.app {A} {B} f a) ρ =
        cong (λ z → up B (From.eval f ρ z)) (sym (Iso.leftInv (valueIso A) (From.eval a ρ)))
        ∙ cong₂ (λ h z → h z) (exact f ρ) (exact a ρ)
