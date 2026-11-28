{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSupportOverlap where

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; Σ-cong-equiv-snd)
open import Cubical.Data.Unit.Base using (tt)
import PureLambdaSyntax as L
import GenerativeAnnotatedScope as S
import GenerativeAnnotationTraversal as Tr
open import GenerativeAnnotation using (ExprCode; FormCode)
open import GenerativeSupportMask
open import GenerativeSupportClosure using (Closed)
open import GenerativeSupportEquivalence using (included-prop; forms; programs)

private variable Γ : L.Ctx

both : Bool → Bool → Bool
both false _ = false
both true y = y

meet : Mask Γ → Mask Γ → Mask Γ
meet nil nil = nil
meet (mark m x) (mark n y) = mark (meet m n) (both x y)

private
  splitB : (x y z : Bool) → Le x (both y z) → Le x y × Le x z
  splitB false y z _ = tt , tt
  splitB true false _ ()
  splitB true true false ()
  splitB true true true _ = tt , tt

  joinB : (x y z : Bool) → Le x y → Le x z → Le x (both y z)
  joinB false _ _ _ _ = tt
  joinB true false z () _
  joinB true true z _ q = q

split : (m n t : Mask Γ) → m ⊆ meet n t → (m ⊆ n) × (m ⊆ t)
split nil nil nil _ = tt , tt
split (mark m x) (mark n y) (mark t z) (p , q) =
  (fst older , fst here) , (snd older , snd here)
  where
  older = split m n t p
  here = splitB x y z q

bounds : (m n t : Mask Γ) → m ⊆ n → m ⊆ t → m ⊆ meet n t
bounds nil nil nil _ _ = tt
bounds (mark m x) (mark n y) (mark t z) (p , h) (q , k) = bounds m n t p q , joinB x y z h k

meet-evidence : (m n t : Mask Γ) → (m ⊆ meet n t) ≃ ((m ⊆ n) × (m ⊆ t))
meet-evidence m n t = isoToEquiv (iso (split m n t) combine section
  (λ h → included-prop m (meet n t) (combine (split m n t h)) h))
  where
  combine : (m ⊆ n) × (m ⊆ t) → m ⊆ meet n t
  combine h = bounds m n t (fst h) (snd h)
  section : (h : (m ⊆ n) × (m ⊆ t)) → split m n t (combine h) ≡ h
  section h i = included-prop m n (fst both-ways) (fst h) i , included-prop m t (snd both-ways) (snd h) i
    where both-ways = split m n t (combine h)

-- Every retained family still has its own entire dependency prefix even
-- after intersecting two separately closed views of an incoming scope.
closed-meet : (s : S.ScopeCode Γ) (m n : Mask Γ) → Closed s m → Closed s n → Closed s (meet m n)
closed-meet S.rootC nil nil _ _ = tt
closed-meet (S.snocC s F) (mark m false) (mark n false) p q = closed-meet s m n p q
closed-meet (S.snocC s F) (mark m false) (mark n true) p (q , _) = closed-meet s m n p q
closed-meet (S.snocC s F) (mark m true) (mark n false) (p , _) q = closed-meet s m n p q
closed-meet (S.snocC s F) (mark m true) (mark n true) (p , h) (q , k) =
  closed-meet s m n p q , bounds (usedF F) m n h k

private
  module Views (A : Type) (P Q : A → Type) where
    Common = Σ[ x ∈ A ] P x × Q x
    Pairing = Σ[ p ∈ Σ A P ] Σ[ q ∈ Σ A Q ] fst p ≡ fst q

    embed : Common → Pairing
    embed (x , p , q) = (x , p) , (x , q) , refl

    read : Pairing → Common
    read ((x , p) , (_ , q) , r) = x , p , subst Q (sym r) q

    match : Common ≃ Pairing
    match = isoToEquiv (iso embed read section retract)
      where
      section : (y : Pairing) → embed (read y) ≡ y
      section ((x , p) , (y , q) , r) i =
        (x , p) , (r i , subst-filler Q (sym r) q (~ i)) , (λ j → r (i ∧ j))
      retract : (x : Common) → read (embed x) ≡ x
      retract (x , p , q) i = x , p , substRefl {B = Q} q i

  module Images {A U V : Type} (P Q : A → Type)
    (left : U ≃ Σ A P) (right : V ≃ Σ A Q) where
    Fork = Σ[ u ∈ U ] Σ[ v ∈ V ] fst (fst left u) ≡ fst (fst right v)

    agree : (Σ[ x ∈ A ] P x × Q x) ≃ Fork
    agree = Views.match A P Q ∙ₑ invEquiv (inner ∙ₑ outer)
      where
      inner : Fork ≃ (Σ[ u ∈ U ] Σ[ y ∈ Σ A Q ] fst (fst left u) ≡ fst y)
      inner = Σ-cong-equiv-snd λ u → Σ-cong-equiv-fst {B = λ y → fst (fst left u) ≡ fst y} right
      outer = Σ-cong-equiv-fst {B = λ x → Σ[ y ∈ Σ A Q ] fst x ≡ fst y} left

-- This includes each branch's full written path to the common parent.
-- A consumer supplies the exact syntax it can express inside one mask.
module Diagram {Γ} (A : Type) (View : Mask Γ → Type) (uses : A → Mask Γ)
  (image : (m : Mask Γ) → View m ≃ (Σ[ x ∈ A ] uses x ⊆ m)) (m n : Mask Γ) where
  Pullback = Σ[ x ∈ View m ] Σ[ y ∈ View n ] fst (fst (image m) x) ≡ fst (fst (image n) y)

  common : View (meet m n) ≃ Pullback
  common = image (meet m n) ∙ₑ Σ-cong-equiv-snd (λ x → meet-evidence (uses x) m n)
    ∙ₑ Images.agree (λ x → uses x ⊆ m) (λ x → uses x ⊆ n) (image m) (image n)

module Fork (m n : Mask Γ) (a : L.Ty) where
  CommonProgram = Σ[ x ∈ ExprCode (select m) a ] Σ[ y ∈ ExprCode (select n) a ]
    Tr.Ren.expr (include m) x ≡ Tr.Ren.expr (include n) y

  -- The comparison between the two differently scoped programs is an
  -- actual path of written syntax in the common ambient telescope.
  -- This equivalence recovers a program using precisely the shared slots.
  program : ExprCode (select (meet m n)) a ≃ CommonProgram
  program = Diagram.common _ (λ m → ExprCode (select m) a) usedE (λ m → programs m a) m n

  CommonFamily = Σ[ x ∈ FormCode (select m) a ] Σ[ y ∈ FormCode (select n) a ]
    Tr.Ren.form (include m) x ≡ Tr.Ren.form (include n) y

  family : FormCode (select (meet m n)) a ≃ CommonFamily
  family = Diagram.common _ (λ m → FormCode (select m) a) usedF (λ m → forms m a) m n
