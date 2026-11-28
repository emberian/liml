{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSubscopePrograms where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Bool.Base using (true; false)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeActions as Act
import GenerativeTelescopeSubstitution as S
import GenerativeAnnotation as N
import GenerativeAnnotationRenaming as R
import GenerativeAnnotationTraversal as Tr
import GenerativeAnnotatedRequest as A
import GenerativeAnnotatedScope as C
import GenerativeFreshAdmission as Fresh
import GenerativeRenamingReflection as Inj
import GenerativeRequestSlice as Slice
import GenerativeSupportMask as M
import GenerativeSupportTerms as Short
import GenerativeSubscopeChart as Chart
import GenerativeSupportClosure as Closed

private variable Γ : L.Ctx

declarations : (s : C.ScopeCode Γ) (m : M.Mask Γ) → Closed.Closed s m → C.ScopeCode (M.select m)
declarations s m hm = Slice.Scope.code (Slice.restrict s m hm)

fit : (s : C.ScopeCode Γ) (m n : M.Mask Γ) (p : m M.⊆ n) (hm : Closed.Closed s m) (hn : Closed.Closed s n) →
  S.RenFit (C.scope (declarations s m hm)) (C.scope (declarations s n hn)) (Chart.embed m n p)
fit C.rootC M.nil M.nil p hm hn ()
fit (C.snocC s B) (M.mark m false) (M.mark n false) p hm hn = fit s m n (fst p) hm hn
fit (C.snocC s B) (M.mark m false) (M.mark n true) p hm (hn , _) v =
  cong G.wkTy (fit s m n (fst p) hm hn v) ∙ Act.ren-comp (Chart.embed m n (fst p)) L.wk
    (G.lookup (C.scope (declarations s m hm)) v)
fit (C.snocC s B) (M.mark m true) (M.mark n false) (_ , ()) hm hn
fit (C.snocC s B) (M.mark m true) (M.mark n true) p (hm , b) (hn , c) =
  R.extend r (C.scope (declarations s m hm)) (C.scope (declarations s n hn)) (fit s m n (fst p) hm hn)
    (cong N.family (sym (Chart.short-form m n (fst p) B b c)) ∙ R.form r (fst (Short.scopeF m B b)))
  where r = Chart.embed m n (fst p)

injective : (m n : M.Mask Γ) (p : m M.⊆ n) → Inj.Injective (Chart.embed m n p)
injective m n p x y q = M.injective m x y
  (sym (Chart.retains m n p x) ∙ cong (M.include n) q ∙ Chart.retains m n p y)

-- This substitution consists of written variables with checked source
-- derivations. Each receiving lookup has the type of its retained source
-- declaration after reindexing along that very substitution.
module At (s : C.ScopeCode Γ) (m n : M.Mask Γ) (p : m M.⊆ n) (hm : Closed.Closed s m) (hn : Closed.Closed s n) where
  small = C.scope (declarations s m hm)
  large = C.scope (declarations s n hn)
  r : L.Ren (M.select m) (M.select n)
  r = Chart.embed m n p
  σ : L.Sub (M.select m) (M.select n)
  σ = Tr.asSub r

  entries : S.SubFit small large σ
  entries v = S.retag (fit s m n p hm hn v ∙ sym (Tr.as-renaming r (G.lookup small v))) (G.var (r v))

  renamed-family : ∀ {a} {B : G.Ty (M.select m) a} → G.Form small B → G.Form large (G.renTy r B)
  renamed-family = S.renameForm {T = small} {U = large} {r = r} (fit s m n p hm hn)

  renamed-term : ∀ {a} {B : G.Ty (M.select m) a} {t} →
    G.Has small B t → G.Has large (G.renTy r B) (L.rename r t)
  renamed-term = S.renameHas {T = small} {U = large} {r = r} (fit s m n p hm hn)

  -- Each independently checked view can supply its own validity proof.
  module Frame (small-ok : G.Valid small) (large-ok : G.Valid large) (d : A.Operands (M.select m)) where
    open Fresh.Frame small large small-ok large-ok r (injective m n p) (fit s m n p hm hn) d public
      using (ahead; behind; same-obligation)
