{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeAnnotationClockLaws where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Path using (Square→compPath; compPathl-cancel)
import PureLambdaSyntax as L
import PureLambdaStructure as S
import PureLambdaDenotation
import PureLambdaMixedCoherence
import GenerativeAnnotationTraversal as Tr
open import GenerativeAnnotation using (ExprCode; term)

private variable
  Γ Δ : L.Ctx
  a : L.Ty

-- The moved equation is about the actual erased traversal, including
-- its written binder annotations and the derivation's βη itinerary.
module Model {ℓ} (K Ticket : Type ℓ) where
  module D = PureLambdaDenotation.Model K Ticket
  private
    module Mixed = PureLambdaMixedCoherence.Model K Ticket using (module At; module H)

  module At {Γ Δ} (σ : Tr.Sub Γ Δ) (δ : D.Env Δ) (a : L.Ty) where
    θ = Tr.erase σ
    γ = D.subEnv θ δ
    private
      module A = Mixed.At (Δ , δ) a
      η = Mixed.H.context δ

    access : (s : ExprCode Γ a) → D.eval (term (Tr.Move.expr σ s)) δ ≡ D.eval (term s) γ
    access s = D.sound (S.eq-path (Tr.Erases.expr-erases σ s)) δ ∙ D.substitution θ (term s) δ

    module Conversion (s t : ExprCode Γ a) (e : term s L.≈ term t) where
      written : term (Tr.Move.expr σ s) L.≈ term (Tr.Move.expr σ t)
      written = L.eq-trans (S.eq-path (Tr.Erases.expr-erases σ s))
        (L.eq-trans (S.subst-eq θ e) (S.eq-path (sym (Tr.Erases.expr-erases σ t))))

      moved = D.sound written δ
      earlier = D.sound e γ

      abstract
        natural : Square moved earlier (access s) (access t)
        natural = A.square
          (A.step (A.equation δ η written))
          (A.step (A.equation γ (λ v → Mixed.H.G.eval⁺ (θ v) η) e))
          (A.chain (A.step (A.equation δ η (S.eq-path (Tr.Erases.expr-erases σ s))))
            (A.step (A.subst-step θ (term s) δ η)))
          (A.chain (A.step (A.equation δ η (S.eq-path (Tr.Erases.expr-erases σ t))))
            (A.step (A.subst-step θ (term t) δ η)))

      -- Both ways of changing environments retain a caller-supplied path.
      -- Removing the common prefix recovers the very same residual path,
      -- even for ticket or key spaces with nontrivial loops.
      module After {y : D.Val a} (p : D.eval (term t) γ ≡ y) where
        after-move = (moved ∙ access t) ∙ p
        before-move = (access s ∙ earlier) ∙ p

        same : after-move ≡ before-move
        same = cong (_∙ p) (sym (Square→compPath natural))

        recover : sym (access s ∙ earlier) ∙ after-move ≡ p
        recover = cong (sym (access s ∙ earlier) ∙_) same ∙
          compPathl-cancel (sym (access s ∙ earlier)) p
