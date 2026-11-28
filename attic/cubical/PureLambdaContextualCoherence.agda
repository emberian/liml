{-# OPTIONS --cubical --safe --guardedness #-}
module PureLambdaContextualCoherence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSet→SquareP)
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Empty.Base using (⊥)
open import PureLambdaDerivationCoherence using (Data; FirstContext; key¹; keyᴰ)
open import PureLambdaObservableCoherence using (Observable)
import PureLambdaObservableCoherence
import PureLambdaNormal as L
import PureLambdaEquations as E
import PureLambdaSoundness as N
import DependentInterfaceActionClock as Clock
import TwoPort as Ports
import TypedHandoff as H

module Model {ℓ} (K T : Type ℓ) where
  module C = PureLambdaObservableCoherence.Model K T
  module D = C.D

  -- Both sides of a linked boundary may be arbitrarily high-order. Only
  -- the still-uninterpreted external symbols and final observation have
  -- an order bound. Supplied semantic operations can be arbitrary functions.
  module Linked {Γ Δ a b} (ctx : FirstContext Δ) (δ : D.Env Δ)
      (supply : L.Sub Γ Δ) (reader : L.Term (Δ L.▻ a) b) where
    current = D.subEnv supply δ
    read : D.Val a → D.Val b
    read x = D.eval reader (D.extend δ x)

    observed-square : ∀ {t u} (e : t L.≈ u) → Observable b →
      Square (cong read (D.sound e current))
             (cong (λ n → read (D.eval (L.embed n) current)) (E.nf-invariant e))
             (cong read (D.normalization t current)) (cong read (D.normalization u current))
    observed-square {t} {u} e vis = C.assemble vis filtered
      where
      filtered : ∀ {z} (g : Data z) (p : C.Probe b z) →
        Square (cong (λ x → C.read p (read x)) (D.sound e current))
          (cong (λ n → C.read p (read (D.eval (L.embed n) current))) (E.nf-invariant e))
          (cong (λ x → C.read p (read x)) (D.normalization t current))
          (cong (λ x → C.read p (read x)) (D.normalization u current))
      filtered g p i j = fst (sq i j)
        where
        module X = C.Experiment (C.experiment δ p)
        module G = X.G.G
        η : G.Env⁺ δ
        η v = subst (G.P _) (X.tracks v) (X.G.reflect (ctx v) (L.head (X.locate v)))
        σ : G.Env⁺ current
        σ v = G.eval⁺ (supply v) η
        package : ∀ {x} → G.P a x → Σ[ w ∈ D.Val _ ] G.P _ w
        package {x} h = C.read p (read x) , X.probe⁺ (G.eval⁺ reader (G.extend⁺ η h))
        path : ∀ {s v : L.Term Γ a} (d : s L.≈ v) →
          package (G.eval⁺ s σ) ≡ package (G.eval⁺ v σ)
        path d i = package (G.sound⁺ d σ i)
        sq = isSet→SquareP (λ _ _ → X.G.total-set g) (path e)
          (λ i → package (G.eval⁺ (L.embed (E.nf-invariant e i)) σ))
          (path (N.normalizes t)) (path (N.normalizes u))

-- Compare actual clock monodromy to the very same model's syntactic paths.
-- No generated self-conversion of the written port name can realize the
-- exchange of the two ports. Externally supplied clock changes still can.
module Port where
  module C = PureLambdaObservableCoherence.Model Ports.TwoPort Unit*
  module D = C.D
  ctx : FirstContext Clock.Γ
  ctx L.vz = key¹
  ctx (L.vs ())
  γ = C.Norm.I.env Clock.cut tt*
  t : L.Term Clock.Γ L.key
  t = L.var L.vz

  no-authored-swap : (e : t L.≈ t) → D.sound e γ ≡ Ports.swap → ⊥
  no-authored-swap e eq = H.route-observable false false
    (cong (λ p → H.readReply p false false) (sym eq ∙ C.M.all-derivations ctx keyᴰ e L.eq-refl γ))
