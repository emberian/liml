{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSupportComposition where

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Sigma.Properties using (ΣPathP)
open import Cubical.Data.Bool.Base using (true; false)
import PureLambdaSyntax as L
open import GenerativeAnnotation
open import GenerativeSupportMask
open import GenerativeSupportTerms
open import GenerativeSupportEquivalence
import GenerativeAnnotationTraversal as Tr
import GenerativeAnnotationLaws as Law

private variable
  Γ : L.Ctx
  a : L.Ty

fuse : (m : Mask Γ) → Mask (select m) → Mask Γ
fuse nil nil = nil
fuse (mark m false) n = mark (fuse m n) false
fuse (mark m true) (mark n b) = mark (fuse m n) b

domain : (m : Mask Γ) (n : Mask (select m)) → select (fuse m n) ≡ select n
domain nil nil = refl
domain (mark m false) n = domain m n
domain (mark m true) (mark n false) = domain m n
domain (mark {a = a} m true) (mark n true) i = domain m n i L.▻ a

route : (m : Mask Γ) (n : Mask (select m)) → PathP (λ i → L.Ren (domain m n i) Γ)
  (include (fuse m n)) (L.thenR (include n) (include m))
route nil nil i ()
route (mark m false) n i v = L.vs (route m n i v)
route (mark m true) (mark n false) i v = L.vs (route m n i v)
route (mark m true) (mark n true) i L.vz = L.vz
route (mark m true) (mark n true) i (L.vs v) = L.vs (route m n i v)

-- Factoring code through two projections retains all extra selected slots
-- until the later mask drops them. Equality identifies the final scope
-- itself, so equality of the restricted code is a displayed path over it.
module Stages {Γ} (m : Mask Γ) (n : Mask (select m)) where
  combined = fuse m n
  layout = domain m n

  private
    module Across (C : L.Ctx → Type)
      (act : ∀ {Γ Δ} → L.Ren Γ Δ → C Γ → C Δ)
      (law : ∀ {Γ Δ Θ} (r : L.Ren Γ Δ) (s : L.Ren Δ Θ) (x : C Γ) →
        act s (act r x) ≡ act (L.thenR r s) x)
      (x : C Γ) (u : C (select m)) (v : C (select n))
      (one-step : act (include m) u ≡ x) (two-step : act (include n) v ≡ u) where
      lifted : PathP (λ i → C (layout i)) (subst C (sym layout) v) v
      lifted i = subst-filler C (sym layout) v (~ i)

      edge : act (include combined) (lifted i0) ≡ x
      edge = (λ i → act (route m n i) (lifted i))
        ∙ sym (law (include n) (include m) v) ∙ cong (act (include m)) two-step ∙ one-step

  module Expr {a} (e : ExprCode Γ a) (p : usedE e ⊆ m)
      (q : usedE (fst (scopeE m e p)) ⊆ n) where
    first = fst (scopeE m e p)
    second = fst (scopeE n first q)
    private
      module Cut = Across (λ Ω → ExprCode Ω a) Tr.Ren.expr
        (λ r s x → Law.RenRen.expr {m = r} {n = s} {o = L.thenR r s} (λ _ → refl) x)
        e first second (snd (scopeE m e p)) (snd (scopeE n first q))

    covered : usedE e ⊆ combined
    covered = necessaryE combined e (Cut.lifted i0 , Cut.edge)
    direct = fst (scopeE combined e covered)

    same : PathP (λ i → ExprCode (layout i) a) direct second
    same = comparable ◁ Cut.lifted
      where
      E = programs combined a
      written = snd (scopeE combined e covered) ∙ sym Cut.edge
      small = Cut.lifted i0
      comparable = sym (retEq E direct) ∙ cong (invEq E)
        (ΣPathP (written , isProp→PathP (λ i → included-prop (usedE (written i)) combined)
          (needE combined direct) (needE combined small))) ∙ retEq E small

  module Form {a} (c : FormCode Γ a) (p : usedF c ⊆ m)
      (q : usedF (fst (scopeF m c p)) ⊆ n) where
    first = fst (scopeF m c p)
    second = fst (scopeF n first q)
    private
      module Cut = Across (λ Ω → FormCode Ω a) Tr.Ren.form
        (λ r s x → Law.RenRen.form {m = r} {n = s} {o = L.thenR r s} (λ _ → refl) x)
        c first second (snd (scopeF m c p)) (snd (scopeF n first q))

    covered : usedF c ⊆ combined
    covered = necessaryF combined c (Cut.lifted i0 , Cut.edge)
    direct = fst (scopeF combined c covered)

    same : PathP (λ i → FormCode (layout i) a) direct second
    same = comparable ◁ Cut.lifted
      where
      E = forms combined a
      written = snd (scopeF combined c covered) ∙ sym Cut.edge
      small = Cut.lifted i0
      comparable = sym (retEq E direct) ∙ cong (invEq E)
        (ΣPathP (written , isProp→PathP (λ i → included-prop (usedF (written i)) combined)
          (needF combined direct) (needF combined small))) ∙ retEq E small
