{-# OPTIONS --cubical --safe --guardedness #-}
module DependentInterfaceTrackedConversion where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.HLevels using (isSet→SquareP)
import DependentInterface
import DependentInterfaceNormalization
import PureLambdaFullCoherence
import PureLambdaNormal as L
import PureLambdaStructure as St
import PureLambdaSoundness as S

module Model {ℓ} (K T : Type ℓ) where
  module I = DependentInterface.Model K T
  module D = I.D
  module N = DependentInterfaceNormalization.Model K T
  module H = PureLambdaFullCoherence.Model K T
  module G = H.G

  -- Several terms and environments can share a chart. A syntactic
  -- substitution gives the source variables executable meanings in that chart.
  graph-eval : ∀ {w Γ a} (t : L.Term Γ a) {γ : D.Env Γ} →
    G.Env⁺ w γ → H.Graph w a
  graph-eval {a = a} t {γ} η = D.eval t γ , H.reify a (G.eval⁺ t η)

  graph-sound : ∀ {w Γ a} {t u : L.Term Γ a} (e : t L.≈ u)
    {γ : D.Env Γ} (η : G.Env⁺ w γ) → graph-eval t η ≡ graph-eval u η
  graph-sound {a = a} e {γ} η i = D.sound e γ i , H.reify a (G.sound⁺ e η i)

  graph-sub : ∀ {w Γ Δ a} (σ : L.Sub Γ Δ) (t : L.Term Γ a)
    {δ : D.Env Δ} (η : G.Env⁺ w δ) →
    graph-eval (L.substT σ t) η ≡ graph-eval t (λ v → G.eval⁺ (σ v) η)
  graph-sub {a = a} σ t {δ} η i =
    D.substitution σ t δ i , H.reify a (λ r → G.sub⁰ σ t (G.weaken η r) i)

  substitution-conversion : ∀ {Γ Δ a} (σ : L.Sub Γ Δ) {t u : L.Term Γ a}
    (e : t L.≈ u) (δ : D.Env Δ) →
    Square (D.sound (St.subst-eq σ e) δ) (D.sound e (D.subEnv σ δ))
      (D.substitution σ t δ) (D.substitution σ u δ)
  substitution-conversion {Δ = Δ} {a} σ {t} {u} e δ i j = fst (square i j)
    where
    η = H.context δ
    square = isSet→SquareP (λ _ _ → H.graphSet (Δ , δ) a)
      (graph-sound (St.subst-eq σ e) η)
      (graph-sound e (λ v → G.eval⁺ (σ v) η))
      (graph-sub σ t η) (graph-sub σ u η)

  -- A tracked map adds an actual environment path after the syntactic
  -- substitution. Sweeping the source conversion along that path pastes
  -- a second square onto the one established in the chart.
  tracked-conversion : ∀ {Γ Δ a} {Ω : I.Context Γ} {Θ : I.Context Δ}
    (θ : I.Map Ω Θ) {t u : L.Term Γ a} (e : t L.≈ u) (δ : I.World Θ) →
    Square (D.sound (St.subst-eq (I.syntax-map θ) e) (I.env Θ δ))
      (D.sound e (I.env Ω (I.on θ δ))) (I.value-sub θ t δ) (I.value-sub θ u δ)
  tracked-conversion {Θ = Θ} θ e δ i j =
    ((λ k → substitution-conversion (I.syntax-map θ) e (I.env Θ δ) k j)
    ∙ (λ k → D.sound e (I.tracks θ δ k) j)) i

  module Tracked {Γ Δ a} {Ω : I.Context Γ} {Θ : I.Context Δ}
    (θ : I.Map Ω Θ) (A : I.Family Ω a) where
    module U = N.Substitution θ A
    module O = U.O
    module B = U.B

    pull-over : (x y : O.Raw) (e : fst x L.≈ fst y) →
      O.Over x y e →
      B.Over (I.substitute {A = A} θ x) (I.substitute {A = A} θ y)
        (St.subst-eq (I.syntax-map θ) e)
    pull-over x y e h i δ = subst (A (I.on θ δ))
      (λ j → tracked-conversion θ e δ (~ j) i) (h i (I.on θ δ))

    -- The receiving world sees the same witnessed normal package whether
    -- the resident was archived before reindexing or normalized afterward.
    substitute-square : (x : O.Raw) → U.normal-substitute (O.normalize x) ≡
      B.normalize (I.substitute {A = A} θ x)
    substitute-square x = sym (fst (B.coherent-over _ _ e
      (λ δ → H.normalization-square e (I.env Θ δ))) compat)
      where
      e = St.subst-eq (I.syntax-map θ) (S.normalizes (fst x))
      compat = pull-over x (O.emit (O.normalize x)) (S.normalizes (fst x))
        (λ i γ → snd (O.observes x i γ))
