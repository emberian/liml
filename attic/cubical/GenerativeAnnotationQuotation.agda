{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeAnnotationQuotation where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Unit.Base using (tt)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeActions as C
open import GenerativeNormalInversion using (dom; cod; left; right)
open import GenerativeAnnotation as N

private variable
  Γ : L.Ctx
  a b : L.Ty
  T : G.Tel Γ
  A : G.Ty Γ a
  B : G.Ty (Γ L.▻ a) b
  t : L.Term Γ a

-- These two records specify what the sender establishes on generating
-- code. Only the 'code' fields have to be transferred. The receiver
-- will check those fields under its own generated telescope.
record FamilyImage (T : G.Tel Γ) (A : G.Ty Γ a) : Type where
  constructor formed
  field
    code : FormCode Γ a
    erases : family code ≡ A
    checked : OkayF T code

record TermImage (T : G.Tel Γ) (A : G.Ty Γ a) (t : L.Term Γ a) : Type where
  constructor authored
  field
    code : ExprCode Γ a
    erases : term code ≡ t
    principal : inferred T code ≡ A
    checked : Okay T code

-- Moving a certificate from the original binder to its emitted one
-- changes only its telescope index. This also works when the quantified
-- type contains an open computed request key.
private
  scopeF : ∀ {T : G.Tel Γ} {A U : G.Ty Γ a} {c : FormCode (Γ L.▻ a) b} →
    U ≡ A → OkayF (G.snoc T A) c → OkayF (G.snoc T U) c
  scopeF {T = T} {c = c} p = subst (λ V → OkayF (G.snoc T V) c) (sym p)

  scopeE : ∀ {T : G.Tel Γ} {A U : G.Ty Γ a} {c : ExprCode (Γ L.▻ a) b} →
    U ≡ A → Okay (G.snoc T A) c → Okay (G.snoc T U) c
  scopeE {T = T} {c = c} p = subst (λ V → Okay (G.snoc T V) c) (sym p)

mutual
  quoteF : G.Form T A → FamilyImage T A
  quoteF G.nameF = formed nameC refl tt
  quoteF (G.replyF k) with quoteE k
  ... | authored t p _ h = formed (replyC t) (cong G.reply p) h
  quoteF (G.piF d f) with quoteF d | quoteF f
  ... | formed a p h | formed b q k = formed (piC a b) (cong₂ G.pi p q)
    (h , scopeF {c = b} p k)
  quoteF (G.sigmaF d f) with quoteF d | quoteF f
  ... | formed a p h | formed b q k = formed (sigmaC a b) (cong₂ G.sigma p q)
    (h , scopeF {c = b} p k)

  quoteE : G.Has T A t → TermImage T A t
  quoteE (G.var v) = authored (varC v) refl refl tt
  quoteE {T = T} (G.lam d b) with quoteF d | quoteE b
  ... | formed a p h | authored t q r k = authored (lamC a t) (cong L.lam q)
    (cong₂ G.pi p (cong (λ D → inferred (G.snoc T D) t) p ∙ r))
    (h , scopeE {c = t} p k)
  quoteE (G.app _ f x) with quoteE f | quoteE x
  ... | authored s p q h | authored t u v k = authored (appC s t) (cong₂ L.app p u)
    (cong₂ G.atTy (cong cod q) u) (h , k , C.eq-path (v ∙ sym (cong dom q)))
  quoteE (G.pair d f x) with quoteF d | quoteE f | quoteE x
  ... | formed c pc hc | authored s p q h | authored t u v k =
    authored (pairC c s t) (cong₂ L.pairT p u) (cong₂ G.sigma q pc)
      (h , scopeF {c = c} q hc , k , C.eq-path (v ∙ sym (cong₂ G.atTy pc p)))
  quoteE (G.first _ x) with quoteE x
  ... | authored c p q h = authored (firstC c) (cong L.firstT p) (cong left q) h
  quoteE (G.second _ _ x) with quoteE x
  ... | authored c p q h = authored (secondC c) (cong L.secondT p)
    (cong₂ G.atTy (cong right q) (cong L.firstT p)) h
  quoteE (G.conv e d x) with quoteF d | quoteE x
  ... | formed c pc hc | authored s p q h = authored (asC s c) p pc
    (h , hc , C.eq-trans (C.eq-path q) (C.eq-trans e (C.eq-path (sym pc))))
