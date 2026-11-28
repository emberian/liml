{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeAnnotationRenaming where

open import Cubical.Foundations.Prelude
import PureLambdaSyntax as L
open import GenerativeTelescope
open import GenerativeNormalInversion using (dom; cod; left; right)
open import GenerativeAnnotation
import GenerativeAnnotationTraversal as Tr
import GenerativeTelescopeActions as E
import GenerativeTelescopeSubstitution as S

private variable
  Γ Δ : L.Ctx
  a b : L.Ty

-- A fresh declaration does not change the lookup of an old slot. These
-- are literal paths of written families, so this lemma applies also to
-- ill-licensed code; synthesis is total before its obligations are paid.
open Tr public using (as-renaming) renaming (rename-erases to expr)

form : (r : L.Ren Γ Δ) (c : FormCode Γ a) → family (Tr.Ren.form r c) ≡ renTy r (family c)
form r c = Tr.RenErases.form-erases r c ∙ as-renaming r (family c)

extend : (r : L.Ren Γ Δ) (T : Tel Γ) (U : Tel Δ) {A : Ty Γ a} {B : Ty Δ a} →
  S.RenFit T U r → B ≡ renTy r A → S.RenFit (snoc T A) (snoc U B) (L.liftR r)
extend r T U {A} h p L.vz = cong wkTy p ∙ sym (E.ren-wk r A)
extend r T U h p (L.vs v) = cong wkTy (h v) ∙ sym (E.ren-wk r (lookup T v))

ren-dom : (r : L.Ren Γ Δ) (A : Ty Γ (a L.⇒ b)) → dom (renTy r A) ≡ renTy r (dom A)
ren-dom r (pi A B) = refl

ren-cod : (r : L.Ren Γ Δ) (A : Ty Γ (a L.⇒ b)) → cod (renTy r A) ≡ renTy (L.liftR r) (cod A)
ren-cod r (pi A B) = refl

ren-left : (r : L.Ren Γ Δ) (A : Ty Γ (a L.⊗ b)) → left (renTy r A) ≡ renTy r (left A)
ren-left r (sigma A B) = refl

ren-right : (r : L.Ren Γ Δ) (A : Ty Γ (a L.⊗ b)) → right (renTy r A) ≡ renTy (L.liftR r) (right A)
ren-right r (sigma A B) = refl

at : (r : L.Ren Γ Δ) {B : Ty (Γ L.▻ a) b} {B′ : Ty (Δ L.▻ a) b} {x : L.Term Γ a} {x′ : L.Term Δ a} →
  B′ ≡ renTy (L.liftR r) B → x′ ≡ L.rename r x → atTy B′ x′ ≡ renTy r (atTy B x)
at r {B} {x = x} q p = cong₂ atTy q p ∙ sym (E.ren-at r B x)

principal : (r : L.Ren Γ Δ) (T : Tel Γ) (U : Tel Δ) → S.RenFit T U r →
  (c : ExprCode Γ a) → inferred U (Tr.Ren.expr r c) ≡ renTy r (inferred T c)
principal r T U h (varC v) = h v
principal r T U h (lamC A t) = cong₂ pi (form r A)
  (principal (L.liftR r) (snoc T (family A)) (snoc U (family (Tr.Ren.form r A))) (extend r T U h (form r A)) t)
principal r T U h (appC f x) = at r
  (cong cod (principal r T U h f) ∙ ren-cod r (inferred T f)) (expr r x)
principal r T U h (pairC B x y) = cong₂ sigma (principal r T U h x) (form (L.liftR r) B)
principal r T U h (firstC p) = cong left (principal r T U h p) ∙ ren-left r (inferred T p)
principal r T U h (secondC p) = at r (cong right (principal r T U h p) ∙ ren-right r (inferred T p))
  (cong L.firstT (expr r p))
principal r T U h (asC t F) = form r F
