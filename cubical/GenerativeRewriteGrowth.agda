{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRewriteGrowth where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_; fiber)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)
import FiberGrowth
import GenerativeTelescope as S
import PureLambdaNormal as L
import GenerativeEmbedding
import GenerativeCutRealization
import GenerativeWarrantInterpretation
import GenerativePaidCutSquare

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  private module E = GenerativeEmbedding.Model Key Ticket Answers using (El; module D)
  private module X = GenerativeCutRealization.Model Key Ticket Answers using (Due; run)
  private module M = GenerativeWarrantInterpretation.Model Key Ticket Answers using (Carries)
  private module Q = GenerativePaidCutSquare.Model Key Ticket Answers using (paid; paid-square)
  private module D = E.D

  -- A repair has already paid the source telescope at the new cases and
  -- supplied its paths on the seams. The program's displayed equality
  -- can now be asked to preserve a specific old path of answer witnesses.
  module At {Γ a} {s : S.Tel Γ} {A : S.Ty Γ a} {t u : L.Term Γ a}
    (V : S.Valid s) (d : S.Has s A t) (h : S.Has s A u) (e : t L.≈ u)
    {o n b} {Old : Type o} {New : Type n} {Rim : Type b}
    (l : Rim → Old) (r : Rim → New) (ρ : Pushout l r → D.Env Γ)
    (due : (z : Pushout l r) → X.Due s (ρ z)) where

    returned : (z : Pushout l r) → I → Type ℓ
    returned z j = E.El A (ρ z) (D.sound e (ρ z) j)

    Execution : (z : Pushout l r) → Type ℓ
    Execution z = PathP (returned z) (X.run V d (ρ z) (due z)) (X.run V h (ρ z) (due z))
    private module P = FiberGrowth.Growth l r Execution using (Saved; Added; Section; restrict; growth-obligations)

    -- Fixing the entire old path matters. Along each identification in
    -- the enlarged fiber, the fresh path must fill a square with it.
    survivors : (old : P.Saved) → fiber P.restrict old ≃
      (Σ[ fresh ∈ P.Added ] ((v : Rim) → SquareP (λ i j → returned (push v i) j)
        (old (l v)) (fresh (r v))
        (λ i → X.run V d (ρ (push v i)) (due (push v i)))
        (λ i → X.run V h (ρ (push v i)) (due (push v i)))))
    survivors = P.growth-obligations

    -- A source-level preservation theorem supplies the fresh paths and
    -- all seam squares directly from the witnesses in the repaired cut.
    canonical : M.Carries e d h → P.Section
    canonical written z = Q.paid V {d = d} {h = h} {e = e} written (ρ z) (due z)

    seam : (written : M.Carries e d h) (v : Rim) →
      SquareP (λ i j → returned (push v i) j)
        (canonical written (inl (l v))) (canonical written (inr (r v)))
        (λ i → X.run V d (ρ (push v i)) (due (push v i)))
        (λ i → X.run V h (ρ (push v i)) (due (push v i)))
    seam written v = Q.paid-square V {d = d} {h = h} {e = e} written
      (λ i → ρ (push v i) , due (push v i))
