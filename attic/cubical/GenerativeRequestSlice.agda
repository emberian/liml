{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRequestSlice where

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Unit.Base using (tt)
open import Cubical.Data.Sigma.Base using (_×_)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as S
import GenerativeTelescopeActions as E
import GenerativeAnnotation as N
import GenerativeAnnotationRenaming as R
import GenerativeAnnotationTraversal as Tr
import GenerativeAnnotatedRequest as A
import GenerativeAnnotatedScope as C
import GenerativeFreshAdmission as Fresh
import GenerativeRequestGate as Gate
open import GenerativeSupportMask
open import GenerativeSupportClosure
import GenerativeSupportTerms as Short

private variable Γ : L.Ctx

-- Restrict a telescope along a dependency-closed mask. Each surviving
-- annotation is written in the smaller prefix and rechecks there.
record Scope (s : C.ScopeCode Γ) (m : Mask Γ) : Type where
  constructor sliced
  field
    code : C.ScopeCode (select m)
    reindexes : S.RenFit (C.scope code) (C.scope s) (include m)
    survives : C.Well s → C.Well code
open Scope

restrict : (s : C.ScopeCode Γ) (m : Mask Γ) → Closed s m → Scope s m
restrict C.rootC nil _ = sliced C.rootC (λ ()) (λ _ → tt)
restrict (C.snocC s F) (mark m false) h = sliced (code p) fits (λ w → survives p (fst w))
  where
  p = restrict s m h
  fits : S.RenFit (C.scope (code p)) (C.scope (C.snocC s F)) (include (mark m false))
  fits v = cong G.wkTy (reindexes p v) ∙ E.ren-comp (include m) L.wk (G.lookup (C.scope (code p)) v)
restrict (C.snocC s F) (mark m true) (h , uses) = sliced (C.snocC (code p) f) fits good
  where
  p = restrict s m h
  r = Short.scopeF m F uses
  f = fst r

  family : N.family F ≡ G.renTy (include m) (N.family f)
  family = cong N.family (sym (snd r)) ∙ R.form (include m) f

  fits : S.RenFit (C.scope (C.snocC (code p) f)) (C.scope (C.snocC s F)) (include (mark m true))
  fits = R.extend (include m) (C.scope (code p)) (C.scope s) (reindexes p) family

  good : C.Well (C.snocC s F) → C.Well (C.snocC (code p) f)
  good (w , q) = survives p w , Fresh.reflectF (include m) (C.scope (code p)) (C.scope s) (injective m)
    (reindexes p) f (subst (N.OkayF (C.scope s)) (sym (snd r)) q)

-- The reply binder can be used regardless of which ambient slots survive.
-- The mask contains all free slots of all annotations inside each operand.
demand : A.Operands Γ → Mask Γ
demand (A.frame k w d c) = join (join (usedE k) (usedE w)) (join (prefix (usedE d)) (prefix (usedE c)))

factor : (m : Mask Γ) (d : A.Operands Γ) → demand d ⊆ m →
  Σ[ t ∈ A.Operands (select m) ] Fresh.frame (include m) t ≡ d
factor m (A.frame k w d c) h =
  A.frame (fst k′) (fst w′) (fst d′) (fst c′) ,
    (λ i → A.frame (snd k′ i) (snd w′ i) (snd d′ i) (snd c′ i))
  where
  b = join (usedE k) (usedE w)
  n = join (prefix (usedE d)) (prefix (usedE c))
  old = trans b (join b n) m (left b n) h
  new = trans n (join b n) m (right b n) h
  k′ = Short.scopeE m k (trans (usedE k) b m (left (usedE k) (usedE w)) old)
  w′ = Short.scopeE m w (trans (usedE w) b m (right (usedE k) (usedE w)) old)
  d′ = Short.scopeE (mark m true) d (bind (usedE d) m
    (trans (prefix (usedE d)) n m (left (prefix (usedE d)) (prefix (usedE c))) new))
  c′ = Short.scopeE (mark m true) c (bind (usedE c) m
    (trans (prefix (usedE c)) n m (right (prefix (usedE d)) (prefix (usedE c))) new))

private
  forget-bound : ∀ {a} (u : Mask (Γ L.▻ a)) (m : Mask Γ) → u ⊆ mark m true → prefix u ⊆ m
  forget-bound (mark _ _) m h = fst h

needs : (m : Mask Γ) (d : A.Operands (select m)) → demand (Fresh.frame (include m) d) ⊆ m
needs m (A.frame k w d c) = merge _ _ m (merge _ _ m (Short.needE m k) (Short.needE m w))
  (merge _ _ m
    (forget-bound (usedE (Tr.Ren.expr (include (mark m true)) d)) m (Short.needE (mark m true) d))
    (forget-bound (usedE (Tr.Ren.expr (include (mark m true)) c)) m (Short.needE (mark m true) c)))

module Compile (s : C.ScopeCode Γ) (d : A.Operands Γ) where
  mask = close s (demand d)
  shortened = restrict s mask (closed s (demand d))
  scope = code shortened
  packet = factor mask d (covers s (demand d))
  operands = fst packet

  complete-source : Fresh.frame (include mask) operands ≡ d
  complete-source = snd packet

  -- Any dependency-closed set of slots carrying this *same complete
  -- source code* contains the computed slice, even when evaluation
  -- would discard some of the original operands.
  smallest : (n : Mask Γ) → Closed s n → (other : A.Operands (select n)) →
    Fresh.frame (include n) other ≡ d → mask ⊆ n
  smallest n closed-other other same = minimal s (demand d) n
    (subst (λ f → demand f ⊆ n) same (needs n other)) closed-other

  -- Given any full declaration admission, a receiver can inspect this
  -- smaller packet, even if the original frame was refused at a late stage.
  module At (well : C.Well s) where
    keep = C.valid scope (survives shortened well)
    whole = C.valid s well
    module Local = A.At (C.scope scope) keep operands
    module Whole = A.At (C.scope s) whole d

    grade : Local.grade Local.receive ≡ Whole.grade Whole.receive
    grade = Fresh.Frame.same-obligation (C.scope scope) (C.scope s) keep whole (include mask) (injective mask)
      (reindexes shortened) operands ∙
      cong (λ q → A.At.grade (C.scope s) whole q (A.At.receive (C.scope s) whole q)) complete-source
