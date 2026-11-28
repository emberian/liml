{-# OPTIONS --safe --cubical --guardedness #-}
module ConversionSyntaxHigherSquarePath where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (lUnit)
import ConversionLambda
import ConversionLambdaInterpretation

module For {ℓ} (Base : Type ℓ) (Op : ConversionLambda.Over.Sort Base → Type ℓ) where
  private
    module L = ConversionLambda.Over Base using (top)
    module T = ConversionLambda.Over.Language Base Op using (Term; var; lam; app; _≈_; eq-beta; eq-trans; eq-refl)
    module I = ConversionLambdaInterpretation.For Base Op using (Val; Env)

  -- First reduce an actual application of the identity function, then
  -- follow the chosen path of the returned term.
  identity-call : ∀ {Γ A} → T.Term Γ A → T.Term Γ A
  identity-call t = T.app (T.lam (T.var L.top)) t

  along : ∀ {Γ A} {t u : T.Term Γ A} → t ≡ u → identity-call t T.≈ u
  along {t = t} p = T.eq-trans (T.eq-beta (T.var L.top) t) (subst (t T.≈_) p T.eq-refl)

  module Model {m} (F : Base → Type m) (k : ∀ {A} → Op A → I.Val F A) where
    private module M = ConversionLambdaInterpretation.For.Model Base Op F k using (eval; invariant; invariant-path)
    read-along : ∀ {Γ A} {t u : T.Term Γ A} (ρ : I.Env F Γ) (p : t ≡ u) →
      M.invariant (along p) ρ ≡ cong (λ w → M.eval w ρ) p
    read-along {t = t} ρ p = sym (lUnit (M.invariant (subst (t T.≈_) p T.eq-refl) ρ)) ∙ M.invariant-path ρ p

    -- Observe the chosen itinerary through any projection of this model.
    observe-along : ∀ {v Γ A} {t u : T.Term Γ A} {V : Type v}
      (observe : I.Val F A → V) (ρ : I.Env F Γ) (p : t ≡ u) →
      cong observe (M.invariant (along p) ρ) ≡ cong (λ w → observe (M.eval w ρ)) p
    observe-along observe ρ p = cong (cong observe) (read-along ρ p)

    module Section {v w Γ A} (X : Type v) (W : Type w) (ρ : I.Env F Γ)
      (build : X → T.Term Γ A) (observe : I.Val F A → W)
      (read : X → W) (point : (x : X) → observe (M.eval (build x) ρ) ≡ read x) where
      -- Keep the chosen certificate opaque when a concrete section
      -- expands into operand-machine execution. Its computation and
      -- observed action are available separately.
      abstract
        itinerary : ∀ {x y : X} → x ≡ y → identity-call (build x) T.≈ build y
        itinerary p = along (congS build p)

        itinerary-computes : ∀ {x y : X} (p : x ≡ y) → itinerary p ≡ along (congS build p)
        itinerary-computes p = refl

        read-itinerary : ∀ {x y : X} (p : x ≡ y) →
          PathP (λ j → point x j ≡ point y j)
            (congS observe (M.invariant (itinerary p) ρ)) (congS read p)
        read-itinerary {x} {y} p =
          subst (λ edge → PathP (λ j → point x j ≡ point y j) edge (congS read p))
            (sym (observe-along observe ρ (congS build p))) (λ j i → point (p i) j)
