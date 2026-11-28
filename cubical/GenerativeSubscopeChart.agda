{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSubscopeChart where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Unit.Base using (tt)
open import Cubical.Data.Sigma.Properties using (ΣPathP; Σ-cong-equiv-snd)
import PureLambdaSyntax as L
import GenerativeSupportMask as M
import GenerativeSupportTerms as Cut
import GenerativeSupportOverlap as O
import GenerativeRawSliceDescent as Raw
import GenerativeSupportEquivalence as Eq
import GenerativeAnnotation as N
import GenerativeAnnotationTraversal as Tr
import GenerativeAnnotationLaws as Law
import GenerativeAnnotationRenaming as Ren
import GenerativeEmbedding

private variable
  Γ : L.Ctx
  a : L.Ty

-- Variable positions of the smaller view have unique ancestors in the
-- larger one, even when unrelated slots lie between them.
embed : (m n : M.Mask Γ) → m M.⊆ n → L.Ren (M.select m) (M.select n)
embed M.nil M.nil _ ()
embed (M.mark m false) (M.mark n false) p = embed m n (fst p)
embed (M.mark m false) (M.mark n true) p v = L.vs (embed m n (fst p) v)
embed (M.mark m true) (M.mark n false) (_ , ())
embed (M.mark m true) (M.mark n true) p = L.liftR (embed m n (fst p))

retains : (m n : M.Mask Γ) (p : m M.⊆ n) (v : L.Var (M.select m) a) →
  M.include n (embed m n p v) ≡ M.include m v
retains M.nil M.nil _ ()
retains (M.mark m false) (M.mark n false) p v = cong L.vs (retains m n (fst p) v)
retains (M.mark m false) (M.mark n true) p v = cong L.vs (retains m n (fst p) v)
retains (M.mark m true) (M.mark n false) (_ , ())
retains (M.mark m true) (M.mark n true) p L.vz = refl
retains (M.mark m true) (M.mark n true) p (L.vs v) = cong L.vs (retains m n (fst p) v)

route : (m n : M.Mask Γ) (p : m M.⊆ n) →
  Path (L.Ren (M.select m) Γ) (L.thenR (embed m n p) (M.include n)) (M.include m)
route m n p i v = retains m n p v i

stable : (m n : M.Mask Γ) (p q : m M.⊆ n) (v : L.Var (M.select m) a) →
  embed m n p v ≡ embed m n q v
stable m n p q v = M.injective n _ _ (retains m n p v ∙ sym (retains m n q v))

compose : (m n t : M.Mask Γ) (p : m M.⊆ n) (q : n M.⊆ t) (h : m M.⊆ t) →
  Path (L.Ren (M.select m) (M.select t)) (L.thenR (embed m n p) (embed n t q)) (embed m t h)
compose m n t p q h i v = M.injective t _ _
  (retains n t q (embed m n p v) ∙ retains m n p v ∙ sym (retains m t h v)) i

meet-left : (m n : M.Mask Γ) → O.meet m n M.⊆ m
meet-left M.nil M.nil = tt
meet-left (M.mark m false) (M.mark n false) = meet-left m n , tt
meet-left (M.mark m false) (M.mark n true) = meet-left m n , tt
meet-left (M.mark m true) (M.mark n false) = meet-left m n , tt
meet-left (M.mark m true) (M.mark n true) = meet-left m n , tt

meet-right : (m n : M.Mask Γ) → O.meet m n M.⊆ n
meet-right M.nil M.nil = tt
meet-right (M.mark m false) (M.mark n false) = meet-right m n , tt
meet-right (M.mark m false) (M.mark n true) = meet-right m n , tt
meet-right (M.mark m true) (M.mark n false) = meet-right m n , tt
meet-right (M.mark m true) (M.mark n true) = meet-right m n , tt

from-meet-left : (m n : M.Mask Γ) → L.Ren (M.select (O.meet m n)) (M.select m)
from-meet-left m n = embed (O.meet m n) m (meet-left m n)

from-meet-right : (m n : M.Mask Γ) → L.Ren (M.select (O.meet m n)) (M.select n)
from-meet-right m n = embed (O.meet m n) n (meet-right m n)

to-join-left : (m n : M.Mask Γ) → L.Ren (M.select m) (M.select (M.join m n))
to-join-left m n = embed m (M.join m n) (M.left m n)

to-join-right : (m n : M.Mask Γ) → L.Ren (M.select n) (M.select (M.join m n))
to-join-right m n = embed n (M.join m n) (M.right m n)

west-route : (m n : M.Mask Γ) (v : L.Var (M.select (O.meet m n)) a) →
  from-meet-left m n v ≡ Raw.west m n v
west-route M.nil M.nil ()
west-route (M.mark m false) (M.mark n false) v = west-route m n v
west-route (M.mark m false) (M.mark n true) v = west-route m n v
west-route (M.mark m true) (M.mark n false) v = cong L.vs (west-route m n v)
west-route (M.mark m true) (M.mark n true) L.vz = refl
west-route (M.mark m true) (M.mark n true) (L.vs v) = cong L.vs (west-route m n v)

east-route : (m n : M.Mask Γ) (v : L.Var (M.select (O.meet m n)) a) →
  from-meet-right m n v ≡ Raw.east m n v
east-route M.nil M.nil ()
east-route (M.mark m false) (M.mark n false) v = east-route m n v
east-route (M.mark m false) (M.mark n true) v = cong L.vs (east-route m n v)
east-route (M.mark m true) (M.mark n false) v = east-route m n v
east-route (M.mark m true) (M.mark n true) L.vz = refl
east-route (M.mark m true) (M.mark n true) (L.vs v) = cong L.vs (east-route m n v)

private
  monic : ∀ {X Y : Type} (P : Y → Type) (proposition : ∀ y → isProp (P y))
    (e : X ≃ Σ Y P) (x y : X) → fst (fst e x) ≡ fst (fst e y) → x ≡ y
  monic P prop e x y p = sym (retEq e x) ∙ cong (invEq e)
    (ΣPathP (p , isProp→PathP (λ i → prop (p i)) (snd (fst e x)) (snd (fst e y)))) ∙ retEq e y

short-form : (m n : M.Mask Γ) (p : m M.⊆ n) (B : N.FormCode Γ a)
  (small : M.usedF B M.⊆ m) (large : M.usedF B M.⊆ n) →
  Tr.Ren.form (embed m n p) (fst (Cut.scopeF m B small)) ≡ fst (Cut.scopeF n B large)
short-form {a = a} m n p B small large = monic (λ t → M.usedF t M.⊆ n)
  (λ t → Eq.included-prop (M.usedF t) n) (Eq.forms n a) _ _
  (Law.RenRen.form {m = embed m n p} {n = M.include n} {o = M.include m} (retains m n p) (fst s) ∙ snd s ∙ sym (snd l))
  where s = Cut.scopeF m B small; l = Cut.scopeF n B large

short-expr : (m n : M.Mask Γ) (p : m M.⊆ n) (e : N.ExprCode Γ a)
  (small : M.usedE e M.⊆ m) (large : M.usedE e M.⊆ n) →
  Tr.Ren.expr (embed m n p) (fst (Cut.scopeE m e small)) ≡ fst (Cut.scopeE n e large)
short-expr {a = a} m n p e small large = monic (λ t → M.usedE t M.⊆ n)
  (λ t → Eq.included-prop (M.usedE t) n) (Eq.programs n a) _ _
  (Law.RenRen.expr {m = embed m n p} {n = M.include n} {o = M.include m} (retains m n p) (fst s) ∙ snd s ∙ sym (snd l))
  where s = Cut.scopeE m e small; l = Cut.scopeE n e large

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  private module Sem = GenerativeEmbedding.Model Key Ticket Answers using (El; EnvLine; ren-family; module D)
  module D = Sem.D using (Env; Val; renEnv)

  module Compare {Γ a} (m n : M.Mask Γ) (p : m M.⊆ n) (B : N.FormCode Γ a)
    (small : M.usedF B M.⊆ m) (large : M.usedF B M.⊆ n)
    (δ : D.Env (M.select n)) (η : D.Env (M.select m))
    (aligns : Sem.EnvLine (D.renEnv (embed m n p) δ) η) where
    smaller = N.family (fst (Cut.scopeF m B small))
    larger = N.family (fst (Cut.scopeF n B large))

    -- The input value is fixed, while the context and any dependencies
    -- of its warrant move along the supplied agreement of retained slots.
    warrant : (x : D.Val a) → Sem.El larger δ x ≡ Sem.El smaller η x
    warrant x = cong (λ A → Sem.El A δ x) change ∙ Sem.ren-family (embed m n p) smaller δ η aligns x
      where
      change = cong N.family (sym (short-form m n p B small large)) ∙ Ren.form (embed m n p) (fst (Cut.scopeF m B small))

    Larger = Σ (D.Val a) (Sem.El larger δ)
    Smaller = Σ (D.Val a) (Sem.El smaller η)

    grant : Larger ≃ Smaller
    grant = Σ-cong-equiv-snd (λ x → pathToEquiv (warrant x))

    grant-value : (z : Larger) → fst (fst grant z) ≡ fst z
    grant-value _ = refl

    restore-value : (z : Smaller) → fst (invEq grant z) ≡ fst z
    restore-value _ = refl
