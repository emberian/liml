{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeStructuralAt where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.HLevels using (isSet→SquareP)
import PureLambdaSyntax as L
import GenerativeTelescope as S
import GenerativeTelescopeActions as C
import GenerativeAtCoherence

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module A = GenerativeAtCoherence.Model K T Answers
  module F = A.F
  module G = F.G
  module B = F.B
  module D = F.D

  -- At the receiving end, an acted-on dependent application crosses two
  -- boundaries. The type of its written argument is retagged, then the
  -- codomain is opened at that argument. At the original end the codomain
  -- can be opened directly. These squares keep the two casts distinct.
  module Boundary {w b} {x₀ y₀ z₀ x₁ z₁ : F.Graph w b}
    (written : x₀ ≡ x₁) (recode : x₀ ≡ y₀) (receive : y₀ ≡ z₀)
    (dispatch : x₁ ≡ z₁) (opened : z₀ ≡ z₁) where

    private
      mid : y₀ ≡ x₁
      mid = sym recode ∙ written

      retag-face : Square recode refl written mid
      retag-face = isSet→SquareP (λ _ _ → F.graphSet w b) recode refl written mid

      at-face : Square receive dispatch mid opened
      at-face = isSet→SquareP (λ _ _ → F.graphSet w b) receive dispatch mid opened

    open-w : (v : I → D.Val b) (h : (i : I) → fst (written i) (v i)) →
      PathP (λ i → fst (opened i) (v i))
        (transport (λ j → fst (receive j) (v i0))
          (transport (λ j → fst (recode j) (v i0)) (h i0)))
        (transport (λ j → fst (dispatch j) (v i1)) (h i1))
    open-w v h = subst
      (λ e → PathP (λ i → fst (opened i) (v i))
        (transport (λ j → fst (receive j) (v i0))
          (transport (λ j → fst (recode j) (v i0)) (h i0)))
        (transport (λ j → fst (dispatch j) (v i1)) e))
      (transportRefl (h i1))
      (λ i → transport (λ j → fst (at-face i j) (v i))
        (transport (λ j → fst (retag-face i j) (v i)) (h i)))

    close-w : (v : I → D.Val b) (h : (i : I) → fst (opened i) (v i)) →
      PathP (λ i → fst (written i) (v i))
        (transport (λ j → fst (recode (~ j)) (v i0))
          (transport (λ j → fst (receive (~ j)) (v i0)) (h i0)))
        (transport (λ j → fst (dispatch (~ j)) (v i1)) (h i1))
    close-w v h = subst
      (λ e → PathP (λ i → fst (written i) (v i))
        (transport (λ j → fst (recode (~ j)) (v i0))
          (transport (λ j → fst (receive (~ j)) (v i0)) (h i0))) e)
      (transportRefl (transport (λ j → fst (dispatch (~ j)) (v i1)) (h i1)))
      (λ i → transport (λ j → fst (retag-face i (~ j)) (v i))
        (transport (λ j → fst (at-face i (~ j)) (v i)) (h i)))

  module Ren {w Γ Δ a b} (r : L.Ren Γ Δ) (Q : S.Ty (Γ L.▻ a) b) (t : L.Term Γ a)
    {δ : D.Env Δ} {γ : D.Env Γ} (η : G.Env⁺ w δ) (ε : G.Env⁺ w γ)
    (q : B.EnvLine (D.renEnv r δ) γ) (h : F.Track (λ v → η (r v)) ε q)
    (p : D.eval (L.rename r t) δ ≡ D.eval t γ)
    (hp : PathP (λ i → G.P w a (p i)) (G.eval⁺ (L.rename r t) η) (G.eval⁺ t ε)) where

    private
      Q′ = S.renTy (L.liftR r) Q
      t′ = L.rename r t

      written : F.tagged (S.renTy r (S.atTy Q t)) η ≡ F.tagged (S.atTy Q t) ε
      written i = (λ v → B.ren-family r (S.atTy Q t) δ γ q v i) , F.ren r (S.atTy Q t) η ε q h i

      opened : F.tagged Q′ (G.extend⁺ η (G.eval⁺ t′ η)) ≡ F.tagged Q (G.extend⁺ ε (G.eval⁺ t ε))
      opened i = (λ v → B.ren-family (L.liftR r) Q (D.extend δ (p i)) (D.extend γ (p i))
          (B.under-ren r δ γ q (p i)) v i) ,
        F.ren (L.liftR r) Q (G.extend⁺ η (hp i)) (G.extend⁺ ε (hp i)) (B.under-ren r δ γ q (p i))
          (λ { L.vz → refl ; (L.vs v) → h v }) i

    open Boundary written (λ i → F.tagged (C.ren-at r Q t i) η)
      (A.at-edge Q′ t′ η) (A.at-edge Q t ε) opened public

  module Sub {w Γ Δ a b} (σ : L.Sub Γ Δ) (Q : S.Ty (Γ L.▻ a) b) (t : L.Term Γ a)
    {δ : D.Env Δ} {γ : D.Env Γ} (η : G.Env⁺ w δ) (ε : G.Env⁺ w γ)
    (q : B.EnvLine (D.subEnv σ δ) γ) (h : F.Track (λ v → G.eval⁺ (σ v) η) ε q)
    (p : D.eval (L.substT σ t) δ ≡ D.eval t γ)
    (hp : PathP (λ i → G.P w a (p i)) (G.eval⁺ (L.substT σ t) η) (G.eval⁺ t ε)) where

    private
      Q′ = S.subTy (L.liftS σ) Q
      t′ = L.substT σ t

      written : F.tagged (S.subTy σ (S.atTy Q t)) η ≡ F.tagged (S.atTy Q t) ε
      written i = (λ v → B.sub-family σ (S.atTy Q t) δ γ q v i) , F.sub σ (S.atTy Q t) η ε q h i

      opened : F.tagged Q′ (G.extend⁺ η (G.eval⁺ t′ η)) ≡ F.tagged Q (G.extend⁺ ε (G.eval⁺ t ε))
      opened i = (λ v → B.sub-family (L.liftS σ) Q (D.extend δ (p i)) (D.extend γ (p i))
          (B.under-sub σ δ γ q (p i)) v i) ,
        F.sub (L.liftS σ) Q (G.extend⁺ η (hp i)) (G.extend⁺ ε (hp i)) (B.under-sub σ δ γ q (p i))
          (λ { L.vz → refl ; {z} (L.vs v) → compPathP' {B = G.P w z}
            (G.ren⁺ L.wk (σ v) (G.extend⁺ η (hp i))) (h v) }) i

    open Boundary written (λ i → F.tagged (C.sub-at σ Q t i) η)
      (A.at-edge Q′ t′ η) (A.at-edge Q t ε) opened public
