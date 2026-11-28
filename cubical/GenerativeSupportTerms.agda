{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSupportTerms where

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Unit.Base using (tt)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Empty.Base using (rec)
import PureLambdaSyntax as L
open import GenerativeAnnotation
open import GenerativeSupportMask
import GenerativeAnnotationTraversal as Tr

private variable
  Γ : L.Ctx
  a : L.Ty

limitVar : (m : Mask Γ) (v : L.Var Γ a) → one v ⊆ m →
  Σ[ u ∈ L.Var (select m) a ] include m u ≡ v
limitVar nil ()
limitVar (mark m false) L.vz (_ , ())
limitVar (mark m true) L.vz h = L.vz , refl
limitVar (mark m false) (L.vs v) (h , _) with limitVar m v h
... | u , p = u , cong L.vs p
limitVar (mark m true) (L.vs v) (h , _) with limitVar m v h
... | u , p = L.vs u , cong L.vs p

private
  split : (m n z : Mask Γ) → join m n ⊆ z → (m ⊆ z) × (n ⊆ z)
  split m n z p = trans m (join m n) z (left m n) p , trans n (join m n) z (right m n) p

-- The second projection identifies the re-embedded *written* code. In
-- particular a footprint inside a discarded argument, binder annotation,
-- or dependent codomain cannot be dropped just because its erasure reduces.
mutual
  scopeF : (m : Mask Γ) (c : FormCode Γ a) → usedF c ⊆ m →
    Σ[ u ∈ FormCode (select m) a ] Tr.Ren.form (include m) u ≡ c
  scopeF m nameC h = nameC , refl
  scopeF m (replyC e) h with scopeE m e h
  ... | u , p = replyC u , cong replyC p
  scopeF m (piC A B) h with split (usedF A) (prefix (usedF B)) m h
  ... | d , b with scopeF m A d | scopeF (mark m true) B (bind (usedF B) m b)
  ...   | u , p | v , q = piC u v , cong₂ piC p q
  scopeF m (sigmaC A B) h with split (usedF A) (prefix (usedF B)) m h
  ... | d , b with scopeF m A d | scopeF (mark m true) B (bind (usedF B) m b)
  ...   | u , p | v , q = sigmaC u v , cong₂ sigmaC p q

  scopeE : (m : Mask Γ) (e : ExprCode Γ a) → usedE e ⊆ m →
    Σ[ u ∈ ExprCode (select m) a ] Tr.Ren.expr (include m) u ≡ e
  scopeE m (varC v) h with limitVar m v h
  ... | u , p = varC u , cong varC p
  scopeE m (lamC A t) h with split (usedF A) (prefix (usedE t)) m h
  ... | d , b with scopeF m A d | scopeE (mark m true) t (bind (usedE t) m b)
  ...   | u , p | v , q = lamC u v , cong₂ lamC p q
  scopeE m (appC f x) h with split (usedE f) (usedE x) m h
  ... | d , b with scopeE m f d | scopeE m x b
  ...   | u , p | v , q = appC u v , cong₂ appC p q
  scopeE m (pairC B x y) h with split (prefix (usedF B)) (join (usedE x) (usedE y)) m h
  ... | d , b with split (usedE x) (usedE y) m b
  ...   | l , r with scopeF (mark m true) B (bind (usedF B) m d) | scopeE m x l | scopeE m y r
  ...     | u , p | v , q | z , k = pairC u v z , cong₃ pairC p q k
  scopeE m (firstC t) h with scopeE m t h
  ... | u , p = firstC u , cong firstC p
  scopeE m (secondC t) h with scopeE m t h
  ... | u , p = secondC u , cong secondC p
  scopeE m (asC t A) h with split (usedE t) (usedF A) m h
  ... | d , b with scopeE m t d | scopeF m A b
  ...   | u , p | v , q = asC u v , cong₂ asC p q

private
  included : (m : Mask Γ) (v : L.Var (select m) a) → one (include m v) ⊆ m
  included nil ()
  included (mark m false) v = included m v , tt
  included (mark m true) L.vz = least m , tt
  included (mark m true) (L.vs v) = included m v , tt

  drop : (n : Mask (Γ L.▻ a)) (m : Mask Γ) → n ⊆ mark m true → prefix n ⊆ m
  drop (mark n _) m h = fst h

  fAt : (m : Mask Γ) → FormCode (select m) a → Mask Γ
  fAt m f = usedF (Tr.Ren.form (include m) f)

  eAt : (m : Mask Γ) → ExprCode (select m) a → Mask Γ
  eAt m e = usedE (Tr.Ren.expr (include m) e)

-- Any re-embedding from the proposed scope necessarily satisfies the
-- same support bound. This converse applies to all finite masks.
mutual
  needF : (m : Mask Γ) (f : FormCode (select m) a) → fAt m f ⊆ m
  needF m nameC = least m
  needF m (replyC k) = needE m k
  needF m (piC A B) = merge (fAt m A) (prefix (fAt (mark m true) B)) m
    (needF m A) (drop (fAt (mark m true) B) m (needF (mark m true) B))
  needF m (sigmaC A B) = merge (fAt m A) (prefix (fAt (mark m true) B)) m
    (needF m A) (drop (fAt (mark m true) B) m (needF (mark m true) B))

  needE : (m : Mask Γ) (e : ExprCode (select m) a) → eAt m e ⊆ m
  needE m (varC v) = included m v
  needE m (lamC A t) = merge (fAt m A) (prefix (eAt (mark m true) t)) m
    (needF m A) (drop (eAt (mark m true) t) m (needE (mark m true) t))
  needE m (appC f x) = merge (eAt m f) (eAt m x) m (needE m f) (needE m x)
  needE m (pairC B x y) = merge (prefix (fAt (mark m true) B)) (join (eAt m x) (eAt m y)) m
    (drop (fAt (mark m true) B) m (needF (mark m true) B))
    (merge (eAt m x) (eAt m y) m (needE m x) (needE m y))
  needE m (firstC t) = needE m t
  needE m (secondC t) = needE m t
  needE m (asC t A) = merge (eAt m t) (fAt m A) m (needE m t) (needF m A)

necessaryF : (m : Mask Γ) (f : FormCode Γ a) →
  (Σ[ u ∈ FormCode (select m) a ] Tr.Ren.form (include m) u ≡ f) → usedF f ⊆ m
necessaryF m f (u , p) = subst (λ c → usedF c ⊆ m) p (needF m u)

necessaryE : (m : Mask Γ) (e : ExprCode Γ a) →
  (Σ[ u ∈ ExprCode (select m) a ] Tr.Ren.expr (include m) u ≡ e) → usedE e ⊆ m
necessaryE m e (u , p) = subst (λ c → usedE c ⊆ m) p (needE m u)
