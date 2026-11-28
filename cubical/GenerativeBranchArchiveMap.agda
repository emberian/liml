{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeBranchArchiveMap where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaNormal as L
import PureLambdaSubstitutions as N
import PureLambdaStructure as P
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as Z
import GenerativeObservationSource as O
import GenerativeObservationArchive as A
import GenerativeBranchSource as B
import GenerativeBranchArchive as W
import GenerativeBranchArchiveStability as Stable
import GenerativeObservationSequence as Q

private variable
  Γ Δ Θ : L.Ctx
  a : L.Ty
  Addr : Type

under-two : L.Sub Γ Δ → L.Sub (Q.result-arity Γ) (Q.result-arity Δ)
under-two σ = L.liftS (L.liftS σ)

input : L.Sub Γ Δ → A.Input Γ → A.Input Δ
input σ (A.pair k t) = A.pair (N.act (N.readSub σ) k) (N.act (N.readSub σ) t)

mutual
  map : L.Sub Γ Δ → W.Block Addr Γ → W.Block Addr Δ
  map σ (W.demand p r) = W.demand (input σ p) (mapWays σ r)

  mapWays : (σ : L.Sub Γ Δ) {p : A.Input Γ} → W.Ways Addr Γ p → W.Ways Addr Δ (input σ p)
  mapWays σ (W.finish d) = W.finish (input (L.liftS σ) d)
  mapWays σ (W.follow d t) = W.follow (input (L.liftS σ) d) (map (under-two σ) t)
  mapWays σ (W.inspect a d yes no) = W.inspect a (input (L.liftS σ) d) (mapWays σ yes) (mapWays σ no)

private
  at-input : ∀ {s : G.Tel Γ} {u : G.Tel Δ} (σ : L.Sub Γ Δ) (fit : Z.SubFit s u σ) (p : O.Operand s) →
    input σ (A.quoteInput p) ≡ A.quoteInput (O.Substitution.operand σ fit p)
  at-input σ fit (O.pay k t kd td) i =
    A.pair (N.normalize-substitute σ k i) (N.normalize-substitute σ t i)

mutual
  by-source : ∀ {s : G.Tel Γ} {u : G.Tel Δ} (σ : L.Sub Γ Δ) (fit : Z.SubFit s u σ) (b : B.Block Addr s) →
    map σ (W.archive b) ≡ W.archive (B.reindex σ fit b)
  by-source σ fit (B.demand p r) i = W.demand (at-input σ fit p i) (by-ways σ fit p r i)

  by-ways : ∀ {s : G.Tel Γ} {u : G.Tel Δ} (σ : L.Sub Γ Δ) (fit : Z.SubFit s u σ)
    (p : O.Operand s) (r : B.Ways Addr s p) →
    PathP (λ i → W.Ways Addr Δ (at-input σ fit p i)) (mapWays σ (W.quoteWays r)) (W.quoteWays (B.reindexWays σ fit p r))
  by-ways {s = s} {u} σ fit p (B.finish d) i =
    W.finish (at-input (L.liftS σ) (Z.liftSub {T = s} {U = u} {θ = σ} {A = G.reply (O.Operand.key p)} fit) d i)
  by-ways {s = s} {u} σ fit p (B.follow d t) i =
    W.follow (at-input (L.liftS σ) (Z.liftSub {T = s} {U = u} {θ = σ} {A = G.reply (O.Operand.key p)} fit) d i)
      (by-source (under-two σ) (Q.output-fit {s = s} {t = u} {σ = σ} fit) t i)
  by-ways {s = s} {u} σ fit p (B.inspect a d yes no) i =
    W.inspect a (at-input (L.liftS σ) (Z.liftSub {T = s} {U = u} {θ = σ} {A = G.reply (O.Operand.key p)} fit) d i)
      (by-ways σ fit p yes i) (by-ways σ fit p no i)

-- Compute the entire relayed wire without a host environment. At the
-- receiving telescope an issuer with a receipt can pay for every new
-- binder using the checked map, regardless of which branch will run.
module Checked {s : G.Tel Γ} {u : G.Tel Δ} (σ : L.Sub Γ Δ) (fit : Z.SubFit s u σ)
    (b : W.Block Addr Γ) (h : W.Receipt s b) where
  source = B.reindex σ fit (W.reopen s b h)
  exact : map σ b ≡ W.archive source
  exact = cong (map σ) (sym (Stable.reissue s b h)) ∙ by-source σ fit (W.reopen s b h)

  pay : G.Valid u → W.Receipt u (map σ b)
  pay V = subst (W.Receipt u) (sym exact) (W.complete V source)
