{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeBranchArchiveComposition where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaNormal as L
import PureLambdaStructure as P
import PureLambdaSubstitutions as N
import GenerativeObservationArchive as A
import GenerativeBranchArchive as W
import GenerativeBranchArchiveMap as M

private variable
  Γ Δ Θ : L.Ctx
  a : L.Ty
  Addr : Type

private
  id-under : {σ : L.Sub Γ Γ} → P.SubEq σ L.idS → P.SubEq (L.liftS {A = a} σ) L.idS
  id-under eq v = P.lift-sub-eq eq v ∙ P.lift-idS v

  unchanged : (σ : L.Sub Γ Γ) → P.SubEq σ L.idS → (x : A.Input Γ) → M.input σ x ≡ x
  unchanged σ eq (A.pair k t) = cong₂ A.pair (label k) (label t)
    where
    label : ∀ {a} (n : L.Nf _ a) → N.act (N.readSub σ) n ≡ n
    label n = (λ i → N.act (λ v → cong L.nf (eq v) i) n) ∙ N.act-id n

  mutual
    no-change : (σ : L.Sub Γ Γ) → P.SubEq σ L.idS → (w : W.Block Addr Γ) → M.map σ w ≡ w
    no-change σ eq (W.demand p r) i = W.demand (unchanged σ eq p i) (no-ways σ eq r i)

    no-ways : (σ : L.Sub Γ Γ) (eq : P.SubEq σ L.idS) {p : A.Input Γ} (r : W.Ways Addr Γ p) →
      PathP (λ i → W.Ways Addr Γ (unchanged σ eq p i)) (M.mapWays σ r) r
    no-ways σ eq (W.finish x) i = W.finish (unchanged (L.liftS σ) (id-under eq) x i)
    no-ways σ eq (W.follow x b) i = W.follow (unchanged (L.liftS σ) (id-under eq) x i)
      (no-change (M.under-two σ) (id-under (id-under eq)) b i)
    no-ways σ eq (W.inspect a x l r) i = W.inspect a (unchanged (L.liftS σ) (id-under eq) x i)
      (no-ways σ eq l i) (no-ways σ eq r i)

  thenS : L.Sub Γ Δ → L.Sub Δ Θ → L.Sub Γ Θ
  thenS σ τ v = L.substT τ (σ v)

  under : (σ : L.Sub Γ Δ) (τ : L.Sub Δ Θ) (θ : L.Sub Γ Θ) → P.SubEq (thenS σ τ) θ →
    P.SubEq (thenS (L.liftS {A = a} σ) (L.liftS τ)) (L.liftS θ)
  under σ τ θ eq v = P.lift-sub-comp σ τ v ∙ P.lift-sub-eq eq v

  compose-input : (σ : L.Sub Γ Δ) (τ : L.Sub Δ Θ) (θ : L.Sub Γ Θ) →
    P.SubEq (thenS σ τ) θ → (x : A.Input Γ) → M.input τ (M.input σ x) ≡ M.input θ x
  compose-input σ τ θ eq (A.pair k t) = cong₂ A.pair (label k) (label t)
    where
    label : ∀ {a} (n : L.Nf _ a) → N.act (N.readSub τ) (N.act (N.readSub σ) n) ≡ N.act (N.readSub θ) n
    label n = N.act-compose (N.readSub σ) (N.readSub τ) n ∙
      (λ i → N.act (N.readSub-compose σ τ i) n) ∙
      (λ i → N.act (λ v → cong L.nf (eq v) i) n)

  mutual
    fusion : (σ : L.Sub Γ Δ) (τ : L.Sub Δ Θ) (θ : L.Sub Γ Θ) (eq : P.SubEq (thenS σ τ) θ)
      (w : W.Block Addr Γ) → M.map τ (M.map σ w) ≡ M.map θ w
    fusion σ τ θ eq (W.demand p r) i = W.demand (compose-input σ τ θ eq p i) (fuse-ways σ τ θ eq r i)

    fuse-ways : (σ : L.Sub Γ Δ) (τ : L.Sub Δ Θ) (θ : L.Sub Γ Θ) (eq : P.SubEq (thenS σ τ) θ)
      {p : A.Input Γ} (r : W.Ways Addr Γ p) →
      PathP (λ i → W.Ways Addr Θ (compose-input σ τ θ eq p i)) (M.mapWays τ (M.mapWays σ r)) (M.mapWays θ r)
    fuse-ways σ τ θ eq (W.finish x) i =
      W.finish (compose-input (L.liftS σ) (L.liftS τ) (L.liftS θ) (under σ τ θ eq) x i)
    fuse-ways σ τ θ eq (W.follow x b) i =
      W.follow (compose-input (L.liftS σ) (L.liftS τ) (L.liftS θ) (under σ τ θ eq) x i)
        (fusion (M.under-two σ) (M.under-two τ) (M.under-two θ)
          (under (L.liftS σ) (L.liftS τ) (L.liftS θ) (under σ τ θ eq)) b i)
    fuse-ways σ τ θ eq (W.inspect a x l r) i =
      W.inspect a (compose-input (L.liftS σ) (L.liftS τ) (L.liftS θ) (under σ τ θ eq) x i)
        (fuse-ways σ τ θ eq l i) (fuse-ways σ τ θ eq r i)

identity : (b : W.Block Addr Γ) → M.map L.idS b ≡ b
identity = no-change L.idS (λ _ → refl)

compose : (σ : L.Sub Γ Δ) (τ : L.Sub Δ Θ) (b : W.Block Addr Γ) →
  M.map τ (M.map σ b) ≡ M.map (λ v → L.substT τ (σ v)) b
compose σ τ = fusion σ τ (thenS σ τ) (λ _ → refl)
