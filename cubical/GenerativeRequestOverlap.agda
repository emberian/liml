{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRequestOverlap where

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Properties using (ΣPathP)
open import Cubical.Data.Bool.Base using (true)
import PureLambdaSyntax as L
import GenerativeAnnotation as N
import GenerativeAnnotationTraversal as Tr
import GenerativeAnnotatedRequest as A
import GenerativeAnnotatedScope as C
import GenerativeFreshAdmission as F
import GenerativeRequestSlice as Slice
import GenerativeRequestGate as Gate
import GenerativeSupportTerms as Short
import GenerativeSupportEquivalence as E
open import GenerativeSupportMask
open import GenerativeSupportClosure using (Closed)
open import GenerativeSupportOverlap using (meet; bounds; closed-meet; module Diagram)

private variable Γ : L.Ctx

private
  expr-monic : ∀ {a} (m : Mask Γ) (x y : N.ExprCode (select m) a) →
    Tr.Ren.expr (include m) x ≡ Tr.Ren.expr (include m) y → x ≡ y
  expr-monic {a = a} m x y p = sym (retEq eq x) ∙ cong (invEq eq)
    (ΣPathP (p , isProp→PathP (λ i → E.included-prop (usedE (p i)) m) (Short.needE m x) (Short.needE m y)))
    ∙ retEq eq y
    where eq = E.programs m a

  frame-monic : (m : Mask Γ) (x y : A.Operands (select m)) →
    F.frame (include m) x ≡ F.frame (include m) y → x ≡ y
  frame-monic m (A.frame k w d c) (A.frame k′ w′ d′ c′) p i = A.frame
    (expr-monic m k k′ (cong A.Operands.key p) i)
    (expr-monic m w w′ (cong A.Operands.permit p) i)
    (expr-monic (mark m true) d d′ (cong A.Operands.destination p) i)
    (expr-monic (mark m true) c c′ (cong A.Operands.callback p) i)

packets : (m : Mask Γ) → A.Operands (select m) ≃ (Σ[ d ∈ A.Operands Γ ] Slice.demand d ⊆ m)
packets m = isoToEquiv (iso expand short section retract)
  where
  expand = λ d → F.frame (include m) d , Slice.needs m d
  short = λ { (d , p) → fst (Slice.factor m d p) }
  section : (z : Σ[ d ∈ A.Operands _ ] Slice.demand d ⊆ m) → expand (short z) ≡ z
  section (d , p) = ΣPathP (q , isProp→PathP (λ i → E.included-prop (Slice.demand (q i)) m) _ p)
    where q = snd (Slice.factor m d p)
  retract : (d : A.Operands (select m)) → short (expand d) ≡ d
  retract d = frame-monic m (short (expand d)) d (snd (Slice.factor m (fst (expand d)) (snd (expand d))))

module Fork (m n : Mask Γ) where
  Pairing = Σ[ x ∈ A.Operands (select m) ] Σ[ y ∈ A.Operands (select n) ]
    F.frame (include m) x ≡ F.frame (include n) y

  -- The matching path covers all four operands, including the two
  -- computations under the future reply binder.
  common : A.Operands (select (meet m n)) ≃ Pairing
  common = Diagram.common _ (λ m → A.Operands (select m)) Slice.demand packets m n

module At {Γ} (s : C.ScopeCode Γ) (w : C.Well s) where
  private
    whole = C.valid s w
    whole-status : A.Operands Γ → Gate.Status
    whole-status d = A.At.grade (C.scope s) whole d (A.At.receive (C.scope s) whole d)
    whole-receipt : A.Operands Γ → Type
    whole-receipt = A.At.Receipt (C.scope s) whole

  module View (m : Mask Γ) (closed : Closed s m) (x : A.Operands (select m)) where
    private
      cut = Slice.restrict s m closed
      visible = Slice.Scope.code cut
      available = C.valid visible (Slice.Scope.survives cut w)
      module Fit = F.Frame (C.scope visible) (C.scope s) available whole (include m) (injective m)
        (Slice.Scope.reindexes cut) x using (module Old; same-obligation; ahead; behind)
    Receipt = Fit.Old.Receipt
    status = Fit.Old.grade Fit.Old.receive
    open Fit public using (same-obligation; ahead; behind)

  module Rejoin (m n : Mask Γ) (left-scope : Closed s m) (right-scope : Closed s n)
    (x : A.Operands (select m)) (y : A.Operands (select n))
    (aligns : F.frame (include m) x ≡ F.frame (include n) y) where
    private
      mask = meet m n
      parent = F.frame (include m) x
      other = F.frame (include n) y
      paid = bounds (Slice.demand parent) m n (Slice.needs m x)
        (subst (λ d → Slice.demand d ⊆ n) (sym aligns) (Slice.needs n y))
      reduced = Slice.factor mask parent paid

    program = fst reduced
    module Left = View m left-scope x
    module Right = View n right-scope y
    module Shared = View mask (closed-meet s m n left-scope right-scope) program

    left-status : Shared.status ≡ Left.status
    left-status = Shared.same-obligation ∙ cong whole-status (snd reduced) ∙ sym Left.same-obligation

    right-status : Shared.status ≡ Right.status
    right-status = Shared.same-obligation ∙ cong whole-status (snd reduced ∙ aligns) ∙ sym Right.same-obligation

    -- An accepted packet on either side pays the shared request. The
    -- staged gate also exposes precisely the first failed requirement.
    from-left : Left.Receipt → Shared.Receipt
    from-left r = Shared.behind (subst whole-receipt (sym (snd reduced)) (Left.ahead r))

    from-right : Right.Receipt → Shared.Receipt
    from-right r = Shared.behind (subst whole-receipt (sym (snd reduced ∙ aligns)) (Right.ahead r))
