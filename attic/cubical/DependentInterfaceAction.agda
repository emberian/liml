{-# OPTIONS --cubical --safe --guardedness #-}
module DependentInterfaceAction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEquiv; invEq; _∙ₑ_; equivΠCod)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-contractFst)
import PureLambdaNormal as L
import PureLambdaCompare as F
import PureLambdaEquations as E
import PureLambdaSoundness as S
import PureLambdaStability as T
import PureLambdaStructure as St
import DependentInterface
import DependentInterfaceNormalization
open import DisplayedRouteFixpoint using (route-fixes)

module Model {ℓ} (Key Ticket : Type ℓ) where
  module I = DependentInterface.Model Key Ticket
  module N = DependentInterfaceNormalization.Model Key Ticket

  -- A displayed code path has a canonical shadow in values. A run also
  -- supplies its own route between the same observed endpoints. Starting
  -- at the final witness, return along the run, then follow the code.
  module Comparison {Γ a} (Ω : I.Context Γ) (A : I.Family Ω a) where
    module O = N.At Ω A

    module Along (x y : O.Normal) (p : fst x ≡ fst y)
      (q : O.observe (O.emit x) ≡ O.observe (O.emit y)) where

      private
        line : fst x ≡ fst y → Type ℓ
        line r = PathP (λ i → O.Proof (L.embed (r i))) (snd x) (snd y)

        seen : (γ : I.World Ω) → _
        seen γ = cong fst (λ i → q i γ)

        code : (γ : I.World Ω) → _
        code γ = cong (λ n → I.D.eval (L.embed n) (I.env Ω γ)) p

      loop : (γ : I.World Ω) → fst (O.observe (O.emit y) γ) ≡ fst (O.observe (O.emit y) γ)
      loop γ = sym (seen γ) ∙ code γ

      Fixed : Type ℓ
      Fixed = (γ : I.World Ω) → subst (A γ) (loop γ) (snd y γ) ≡ snd y γ

      -- This classifies the whole path space. Each fixed-point witness
      -- retains its own higher identifications.
      survival : (x ≡ y) ≃ Fixed
      survival = invEquiv (O.normal-path x y) ∙ₑ Σ-contractFst {B = line} (p , F.nfSet _ _ p) ∙ₑ
        isoToEquiv (iso (λ w γ i → w i γ) (λ d i γ → d γ i) (λ _ → refl) (λ _ → refl)) ∙ₑ
        equivΠCod (λ γ → route-fixes (A γ) (seen γ) (code γ) (λ i → snd (q i γ)))

      -- A proposition at the returned value always admits this
      -- identification, including when that value has nontrivial clocks.
      survives-proposition : ((γ : I.World Ω) → isProp (A γ (fst (O.observe (O.emit y) γ)))) →
        x ≡ y
      survives-proposition mere = invEq survival (λ γ → mere γ _ _)

  -- Compare a single successful normalized substitution with reading the
  -- original witness at the world selected by its map.
  module One {Γ Δ a} {Ω : I.Context Γ} {Θ : I.Context Δ}
             (θ : I.Map Ω Θ) (A : I.Family Ω a) where
    module M = N.Substitution θ A

    reindexes : (n : M.O.Normal) → (λ δ → M.O.observe (M.O.emit n) (I.on θ δ)) ≡
      M.B.observe (M.B.emit (M.normal-substitute n))
    reindexes n = M.observe-substitute (M.O.emit n) ∙
      M.B.observes (I.substitute {A = A} θ (M.O.emit n))

  module Identity {Γ a} (Ω : I.Context Γ) (A : I.Family Ω a) where
    private module U = One (I.identity {Ω = Ω}) A

    module At (n : U.M.O.Normal) where
      code = cong L.nf (St.subst-id (L.embed (fst n))) ∙ T.normal-stable (fst n)
      views = sym (U.reindexes n)
      open Comparison.Along Ω A (U.M.normal-substitute n) n code views public

  module Composite {Γ Δ Ξ a} {Ω : I.Context Γ} {Θ : I.Context Δ} {Φ : I.Context Ξ}
    (θ : I.Map Ω Θ) (τ : I.Map Θ Φ) (A : I.Family Ω a) where
    private
      module P = One θ A
      module Q = One τ (I.pull θ A)
      module R = One (I.compose θ τ) A

    module At (n : P.M.O.Normal) where
      staged = Q.M.normal-substitute (P.M.normal-substitute n)
      fused = R.M.normal-substitute n

      code : fst staged ≡ fst fused
      code = E.nf-invariant (St.subst-eq (I.syntax-map τ)
                 (L.eq-sym (S.normalizes (L.substT (I.syntax-map θ) (L.embed (fst n))))))
           ∙ cong L.nf (St.subst-comp (I.syntax-map θ) (I.syntax-map τ) (L.embed (fst n)))

      views : R.M.B.observe (R.M.B.emit staged) ≡ R.M.B.observe (R.M.B.emit fused)
      views = sym (Q.reindexes (P.M.normal-substitute n))
            ∙ (λ i δ → P.reindexes n (~ i) (I.on τ δ)) ∙ R.reindexes n

      open Comparison.Along Φ (I.pull (I.compose θ τ) A) staged fused code views public

  -- Two changes of cut can agree on every instruction and world and
  -- still specify different paths for the variables at those worlds.
  module Retracking {Γ Δ a} (Ω : I.Context Γ) (Θ : I.Context Δ)
    (σ : L.Sub Γ Δ) (m : I.World Θ → I.World Ω)
    (r s : (δ : I.World Θ) → Path (I.D.Env Γ) (I.D.subEnv σ (I.env Θ δ)) (I.env Ω (m δ)))
    (A : I.Family Ω a) where
    private
      module P = One (I.map {Ω = Ω} {Ψ = Θ} σ m r) A
      module Q = One (I.map {Ω = Ω} {Ψ = Θ} σ m s) A

    module At (n : P.M.O.Normal) where
      left = P.M.normal-substitute n
      right = Q.M.normal-substitute n

      views : Q.M.B.observe (Q.M.B.emit left) ≡ Q.M.B.observe (Q.M.B.emit right)
      views = sym (P.reindexes n) ∙ Q.reindexes n

      open Comparison.Along Θ (λ δ → A (m δ)) left right refl views public
