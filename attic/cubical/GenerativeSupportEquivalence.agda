{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSupportEquivalence where

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Properties using (ΣPathP)
open import Cubical.Data.Unit using (isPropUnit)
open import Cubical.Data.Bool.Base using (false; true)
import PureLambdaSyntax as L
open import GenerativeAnnotation
open import GenerativeSupportMask
open import GenerativeSupportTerms
import GenerativeAnnotationTraversal as Tr

private variable
  Γ : L.Ctx
  a : L.Ty

private
  fAt : (m : Mask Γ) → FormCode (select m) a → Mask Γ
  fAt m c = usedF (Tr.Ren.form (include m) c)

  eAt : (m : Mask Γ) → ExprCode (select m) a → Mask Γ
  eAt m e = usedE (Tr.Ren.expr (include m) e)

  propLe : ∀ x y → isProp (Le x y)
  propLe false y = isPropUnit
  propLe true false ()
  propLe true true = isPropUnit

included-prop : (m n : Mask Γ) → isProp (m ⊆ n)
included-prop nil nil = isPropUnit
included-prop (mark m x) (mark n y) (u , p) (v , q) i =
  included-prop m n u v i , propLe x y p q i

-- Restricting expanded code recovers its original syntax for every
-- candidate coverage proof. The variable case uses injectivity of the
-- selected handles. Higher-order binders recursively select their top.
mutual
  roundF : (m : Mask Γ) (c : FormCode (select m) a) (p : fAt m c ⊆ m) →
    fst (scopeF m (Tr.Ren.form (include m) c) p) ≡ c
  roundF m nameC p = refl
  roundF m (replyC e) p = cong replyC (roundE m e p)
  roundF m (piC A B) p = cong₂ piC (roundF m A (fst bounds))
    (roundF (mark m true) B (bind (fAt (mark m true) B) m (snd bounds)))
    where bounds = split (fAt m A) (prefix (fAt (mark m true) B)) m p
  roundF m (sigmaC A B) p = cong₂ sigmaC (roundF m A (fst bounds))
    (roundF (mark m true) B (bind (fAt (mark m true) B) m (snd bounds)))
    where bounds = split (fAt m A) (prefix (fAt (mark m true) B)) m p

  roundE : (m : Mask Γ) (e : ExprCode (select m) a) (p : eAt m e ⊆ m) →
    fst (scopeE m (Tr.Ren.expr (include m) e) p) ≡ e
  roundE m (varC v) p = cong varC (injective m _ v (snd (limitVar m (include m v) p)))
  roundE m (lamC A t) p = cong₂ lamC (roundF m A (fst bounds))
    (roundE (mark m true) t (bind (eAt (mark m true) t) m (snd bounds)))
    where bounds = split (fAt m A) (prefix (eAt (mark m true) t)) m p
  roundE m (appC f x) p = cong₂ appC (roundE m f (fst bounds)) (roundE m x (snd bounds))
    where bounds = split (eAt m f) (eAt m x) m p
  roundE m (pairC B x y) p = cong₃ pairC (roundF (mark m true) B (bind loc m (fst both)))
    (roundE m x (fst fields)) (roundE m y (snd fields))
    where
    loc = fAt (mark m true) B
    both = split (prefix loc) (join (eAt m x) (eAt m y)) m p
    fields = split (eAt m x) (eAt m y) m (snd both)
  roundE m (firstC t) p = cong firstC (roundE m t p)
  roundE m (secondC t) p = cong secondC (roundE m t p)
  roundE m (asC t A) p = cong₂ asC (roundE m t (fst bounds)) (roundF m A (snd bounds))
    where bounds = split (eAt m t) (fAt m A) m p

forms : (m : Mask Γ) (a : L.Ty) →
  FormCode (select m) a ≃ (Σ[ c ∈ FormCode Γ a ] usedF c ⊆ m)
forms m a = isoToEquiv (iso (λ c → Tr.Ren.form (include m) c , needF m c)
  (λ { (c , p) → fst (scopeF m c p) }) section (λ c → roundF m c (needF m c)))
  where
  section : (z : Σ[ c ∈ FormCode _ a ] usedF c ⊆ m) → _
  section (c , p) = ΣPathP (q , isProp→PathP (λ i → included-prop (usedF (q i)) m) _ p)
    where q = snd (scopeF m c p)

programs : (m : Mask Γ) (a : L.Ty) →
  ExprCode (select m) a ≃ (Σ[ e ∈ ExprCode Γ a ] usedE e ⊆ m)
programs m a = isoToEquiv (iso (λ e → Tr.Ren.expr (include m) e , needE m e)
  (λ { (e , p) → fst (scopeE m e p) }) section (λ e → roundE m e (needE m e)))
  where
  section : (z : Σ[ e ∈ ExprCode _ a ] usedE e ⊆ m) → _
  section (e , p) = ΣPathP (q , isProp→PathP (λ i → included-prop (usedE (q i)) m) _ p)
    where q = snd (scopeE m e p)
