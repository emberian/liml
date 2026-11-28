{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeEnvironmentExecution where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (retEq)
import PureLambdaSyntax as L
import GenerativeTelescope as S
import GenerativeTelescopeSubstitution as Z
import GenerativeEnvironmentComposition
import GenerativeSubstitutionDispatch
import SemanticCutAction

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module A = GenerativeEnvironmentComposition.Model K T Answers using (execute; execute-id; module Chain; module I; module B; module Store)
  private module E = SemanticCutAction.Model K T using (move; move-identity; move-compose)
  private module V = GenerativeSubstitutionDispatch.Model K T Answers using (classify; route; Dispatch)
  private module I = A.I
  private module B = A.B
  open A.Store using (store; presentation)

  -- A resident may select a different implementation of the store's cut
  -- isomorphism. Its chosen path participates in all incoming and outgoing
  -- actions. Specializing below uses the canonical variable dictionary.
  module At (cut : ∀ {Γ} (s : S.Tel Γ) → store s ≡ B.worlds s) where
    -- An executable map is paid by the substitution's own term derivations.
    -- The store presentation lets us reuse the ordinary nested telescope as
    -- its public domain and codomain.
    executable : ∀ {Γ Δ} {s : S.Tel Γ} {u : S.Tel Δ} (σ : L.Sub Γ Δ) →
      Z.SubFit s u σ → I.Map (B.worlds s) (B.worlds u)
    executable {s = s} {u} σ fit = fst (E.move (cut s) (cut u)) (A.execute {s = s} {u} σ fit)

    written : ∀ {Γ Δ} {s : S.Tel Γ} {u : S.Tel Δ} (σ : L.Sub Γ Δ) (fit : Z.SubFit s u σ) →
      Path (L.Sub Γ Δ) (I.syntax-map (executable {s = s} {u} σ fit)) σ
    written {s = s} {u} σ fit i v = I.syntax-map
      (transport-filler (λ j → I.Map (cut s j) (cut u j))
        (A.execute {s = s} {u} σ fit) (~ i)) v

    unit : ∀ {Γ} (s : S.Tel Γ) → executable {s = s} {s} L.idS (Z.identity {T = s}) ≡ I.identity
    unit s = cong (fst (E.move p p)) (A.execute-id s) ∙ E.move-identity p
      where p = cut s

    module Chain {Γ Δ Ξ} (s : S.Tel Γ) (u : S.Tel Δ) (z : S.Tel Ξ)
      (σ : L.Sub Γ Δ) (τ : L.Sub Δ Ξ) (f : Z.SubFit s u σ) (g : Z.SubFit u z τ) where
      private module Machine = A.Chain {s = s} {u} {z} σ τ f g using (στ; fusion)

      runs-together : executable {s = s} {z} Machine.στ (Z.compose {T = s} {u} {z} f g) ≡ I.compose (executable {s = s} {u} σ f) (executable {s = u} {z} τ g)
      runs-together = cong (fst (E.move p r)) Machine.fusion ∙
        E.move-compose p q r (A.execute {s = s} {u} σ f) (A.execute {s = u} {z} τ g)
        where
        p = cut s
        q = cut u
        r = cut z

      dispatch : V.Dispatch s (B.worlds z)
      dispatch = fst (V.classify s (B.worlds z)) (executable {s = s} {z} Machine.στ (Z.compose {T = s} {u} {z} f g))

      paid-route : dispatch ≡ V.route {T = s} {u} {B.worlds z}
        (fst (V.classify s (B.worlds u)) (executable {s = s} {u} σ f))
        (fst (V.classify u (B.worlds z)) (executable {s = u} {z} τ g))
      paid-route = cong (fst (V.classify s (B.worlds z))) (runs-together ∙ (λ i →
        I.compose (retEq (V.classify s (B.worlds u)) (executable {s = s} {u} σ f) (~ i))
                  (retEq (V.classify u (B.worlds z)) (executable {s = u} {z} τ g) (~ i))))

  open At (λ s → sym (presentation s)) public
