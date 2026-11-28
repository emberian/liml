{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRawSliceCoordinates where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; invEq; secEq; fiber; idEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; Σ-cong-equiv-snd; ≃-×; fiberProjEquiv)
import PureLambdaSyntax as L
import GenerativeSupportMask as M
import GenerativeSubscopeChart as C
import GenerativeRawSliceDescent as Raw
import CarryComposition

complement : ∀ {Γ} → M.Mask Γ → M.Mask Γ
complement M.nil = M.nil
complement (M.mark m false) = M.mark (complement m) true
complement (M.mark m true) = M.mark (complement m) false

module Model {ℓ} (Key Ticket : Type ℓ) where
  private module Cuts = Raw.Model Key Ticket using (module D; module Branches)
  module D = Cuts.D using (Env; renEnv)

  -- Both outputs of the existing raw pullback equivalence are the
  -- literal environment restrictions along the two mask inclusions.
  west-raw : ∀ {Γ} (m n : M.Mask Γ) (u : D.Env (M.select (M.join m n))) →
    Path (D.Env (M.select m)) (fst (Cuts.Branches.views m n u)) (D.renEnv (C.to-join-left m n) u)
  west-raw M.nil M.nil u i ()
  west-raw (M.mark m false) (M.mark n false) u i v = west-raw m n u i v
  west-raw (M.mark m false) (M.mark n true) u i v = west-raw m n (λ v → u (L.vs v)) i v
  west-raw (M.mark m true) (M.mark n false) u i L.vz = u L.vz
  west-raw (M.mark m true) (M.mark n false) u i (L.vs v) = west-raw m n (λ v → u (L.vs v)) i v
  west-raw (M.mark m true) (M.mark n true) u i L.vz = u L.vz
  west-raw (M.mark m true) (M.mark n true) u i (L.vs v) = west-raw m n (λ v → u (L.vs v)) i v

  east-raw : ∀ {Γ} (m n : M.Mask Γ) (u : D.Env (M.select (M.join m n))) →
    Path (D.Env (M.select n)) (snd (Cuts.Branches.views m n u)) (D.renEnv (C.to-join-right m n) u)
  east-raw M.nil M.nil u i ()
  east-raw (M.mark m false) (M.mark n false) u i v = east-raw m n u i v
  east-raw (M.mark m false) (M.mark n true) u i L.vz = u L.vz
  east-raw (M.mark m false) (M.mark n true) u i (L.vs v) = east-raw m n (λ v → u (L.vs v)) i v
  east-raw (M.mark m true) (M.mark n false) u i v = east-raw m n (λ v → u (L.vs v)) i v
  east-raw (M.mark m true) (M.mark n true) u i L.vz = u L.vz
  east-raw (M.mark m true) (M.mark n true) u i (L.vs v) = east-raw m n (λ v → u (L.vs v)) i v

  module Partition {Γ} (m : M.Mask Γ) where
    Full = D.Env Γ
    Present = D.Env (M.select m)
    Missing = D.Env (M.select (complement m))
    project : Full → Present
    project = D.renEnv (M.include m)
    omit : Full → Missing
    omit = D.renEnv (M.include (complement m))

  private
    merge : ∀ {Γ} (m : M.Mask Γ) → Partition.Present m → Partition.Missing m → D.Env Γ
    merge M.nil ρ δ ()
    merge (M.mark m false) ρ δ L.vz = δ L.vz
    merge (M.mark m false) ρ δ (L.vs v) = merge m ρ (λ v → δ (L.vs v)) v
    merge (M.mark m true) ρ δ L.vz = ρ L.vz
    merge (M.mark m true) ρ δ (L.vs v) = merge m (λ v → ρ (L.vs v)) δ v

    present : ∀ {Γ} (m : M.Mask Γ) (ρ : Partition.Present m) (δ : Partition.Missing m) →
      Path (Partition.Present m) (Partition.project m (merge m ρ δ)) ρ
    present M.nil ρ δ i ()
    present (M.mark m false) ρ δ i v = present m ρ (λ v → δ (L.vs v)) i v
    present (M.mark m true) ρ δ i L.vz = ρ L.vz
    present (M.mark m true) ρ δ i (L.vs v) = present m (λ v → ρ (L.vs v)) δ i v

    missing : ∀ {Γ} (m : M.Mask Γ) (ρ : Partition.Present m) (δ : Partition.Missing m) →
      Path (Partition.Missing m) (Partition.omit m (merge m ρ δ)) δ
    missing M.nil ρ δ i ()
    missing (M.mark m false) ρ δ i L.vz = δ L.vz
    missing (M.mark m false) ρ δ i (L.vs v) = missing m ρ (λ v → δ (L.vs v)) i v
    missing (M.mark m true) ρ δ i v = missing m (λ v → ρ (L.vs v)) δ i v

    full : ∀ {Γ} (m : M.Mask Γ) (ρ : D.Env Γ) →
      Path (D.Env Γ) (merge m (Partition.project m ρ) (Partition.omit m ρ)) ρ
    full M.nil ρ i ()
    full (M.mark m false) ρ i L.vz = ρ L.vz
    full (M.mark m false) ρ i (L.vs v) = full m (λ v → ρ (L.vs v)) i v
    full (M.mark m true) ρ i L.vz = ρ L.vz
    full (M.mark m true) ρ i (L.vs v) = full m (λ v → ρ (L.vs v)) i v

  split : ∀ {Γ} (m : M.Mask Γ) → D.Env Γ ≃ (Partition.Present m × Partition.Missing m)
  split {Γ} m = isoToEquiv (iso {A = D.Env Γ} {B = Partition.Present m × Partition.Missing m}
    (λ ρ → Partition.project m ρ , Partition.omit m ρ) (λ z → merge m (fst z) (snd z))
    (λ { (ρ , δ) i → present m ρ δ i , missing m ρ δ i }) (full m))

  -- Pinning the visible values leaves precisely the skipped raw slots.
  -- Empty raw arities in the complement obstruct the full origin.
  hidden : ∀ {Γ} (m : M.Mask Γ) (ρ : Partition.Present m) →
    fiber {B = Partition.Present m} (Partition.project m) ρ ≃ Partition.Missing m
  hidden m ρ = Σ-cong-equiv-fst {B = λ (z : Partition.Present m × Partition.Missing m) → Path (Partition.Present m) (fst z) ρ} (split m)
    ∙ₑ invEquiv (fiberProjEquiv (Partition.Present m) (λ _ → Partition.Missing m) ρ)

  hidden-read : ∀ {Γ} (m : M.Mask Γ) (ρ : Partition.Present m)
    (z : fiber {B = Partition.Present m} (Partition.project m) ρ) →
    Path (Partition.Missing m) (fst (hidden m ρ) z) (Partition.omit m (fst z))
  hidden-read m ρ (γ , p) = transportRefl {A = Partition.Missing m} (Partition.omit m γ)

  hidden-write : ∀ {Γ} (m : M.Mask Γ) (ρ : Partition.Present m) (δ : Partition.Missing m) →
    Path (Partition.Missing m) (Partition.omit m (fst (invEq (hidden m ρ) δ))) δ
  hidden-write m ρ δ = sym (hidden-read m ρ (invEq (hidden m ρ) δ)) ∙ secEq (hidden m ρ) δ

  module Branches {Γ} (m n : M.Mask Γ) where
    module R = Raw.Model.Branches Key Ticket m n using (West; East; Shared; Union; left; right; views; residual)
    private
      j = M.join m n
      into : D.Env Γ → R.Union
      into = Partition.project j

    views : D.Env Γ → R.West × R.East
    views ρ = Partition.project m ρ , Partition.project n ρ

    coordinates : (ρ : D.Env Γ) → R.views (into ρ) ≡ views ρ
    coordinates ρ = first ∙ last
      where
      midway : R.West × R.East
      midway = D.renEnv (C.to-join-left m n) (into ρ) , D.renEnv (C.to-join-right m n) (into ρ)
      first : R.views (into ρ) ≡ midway
      first i = west-raw m n (into ρ) i , east-raw m n (into ρ) i
      last : midway ≡ views ρ
      last i = (λ v → ρ (C.retains m j (M.left m n) v i)) , (λ v → ρ (C.retains n j (M.right m n) v i))

    factor : (x : R.West) (y : R.East) → fiber views (x , y) ≃
      (Σ[ z ∈ fiber R.views (x , y) ] fiber {B = R.Union} into (fst z))
    factor x y = Σ-cong-equiv-snd (λ (ρ : D.Env Γ) → pathToEquiv (λ i → coordinates ρ (~ i) ≡ (x , y)))
      ∙ₑ CarryComposition.carry-composition {A = R.West × R.East} {B = R.Union} {C = D.Env Γ} R.views into (x , y)

    origins : (x : R.West) (y : R.East) → fiber views (x , y) ≃
      (Path R.Shared (R.left x) (R.right y) × Partition.Missing j)
    origins x y = factor x y ∙ₑ Σ-cong-equiv-snd (λ (z : fiber R.views (x , y)) → hidden j (fst z))
      ∙ₑ ≃-× (R.residual x y) (idEquiv (Partition.Missing j))

    -- Captures usually retain one track to each projection. This is the
    -- convention of the proof-valued receiver that checks an unknown origin.
    Written : R.West → R.East → Type ℓ
    Written x y = Σ[ ρ ∈ D.Env Γ ]
      Path R.West x (Partition.project m ρ) × Path R.East y (Partition.project n ρ)

    written : (x : R.West) (y : R.East) → Written x y ≃
      (Path R.Shared (R.left x) (R.right y) × Partition.Missing j)
    written x y = isoToEquiv (iso {A = Written x y} {B = fiber views (x , y)}
      (λ { (ρ , p , q) → ρ , (λ i → p (~ i) , q (~ i)) })
      (λ { (ρ , p) → ρ , (λ i → fst (p (~ i))) , (λ i → snd (p (~ i))) })
      (λ _ → refl) (λ _ → refl)) ∙ₑ origins x y
