{-# OPTIONS --cubical --safe --guardedness #-}
module PureLambdaObservableCoherence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.HLevels using (isSet→SquareP)
open import PureLambdaDerivationCoherence using (Data; keyᴰ; ticketᴰ; FirstOrder; FirstContext)
import PureLambdaDerivationCoherence as C
import PureLambdaNormal as L
import PureLambdaEquations as E
import PureLambdaSoundness as N
import DependentInterfaceNormalization

-- Result functions can consume entire first-order operations as arguments.
data Observable : L.Ty → Type where
  key² : Observable L.key
  ticket² : Observable L.ticket
  pair² : ∀ {a b} → Observable a → Observable b → Observable (a L.⊗ b)
  fun² : ∀ {a b} → FirstOrder a → Observable b → Observable (a L.⇒ b)

module Model {ℓ} (K T : Type ℓ) where
  module M = C.Model K T
  module D = M.D
  module Norm = DependentInterfaceNormalization.Model K T

  -- Probes supply actual arbitrary semantic operations, not just written
  -- programs. They can select either component and continue observing it.
  data Probe : L.Ty → L.Ty → Type ℓ where
    stop : ∀ {a} → Probe a a
    left : ∀ {a b z} → Probe a z → Probe (a L.⊗ b) z
    right : ∀ {a b z} → Probe b z → Probe (a L.⊗ b) z
    supply : ∀ {a b z} → FirstOrder a → D.Val a → Probe b z → Probe (a L.⇒ b) z

  read : ∀ {a z} → Probe a z → D.Val a → D.Val z
  read stop x = x
  read (left p) x = read p (fst x)
  read (right p) x = read p (snd x)
  read (supply a x p) f = read p (f x)

  -- Extend the chart once per supplied probe argument. Each argument then
  -- has a fresh symbolic name, irrespective of how it behaves at runtime.
  record Experiment {Ξ a z} (δ : D.Env Ξ) (p : Probe a z) : Type ℓ where
    constructor observed
    field
      symbols : L.Ctx
      values : D.Env symbols
      locate : L.Ren Ξ symbols
      tracks : ∀ {t} (v : L.Var Ξ t) → values (locate v) ≡ δ v
    module G = M.Chart values
    field
      probe⁺ : ∀ {x} → G.G.P a x → G.G.P z (read p x)

  experiment : ∀ {Ξ a z} (δ : D.Env Ξ) (p : Probe a z) → Experiment δ p
  experiment {Ξ} δ stop = observed Ξ δ L.idR (λ _ → refl) (λ h → h)
  experiment δ (left p) with experiment δ p
  ... | observed Δ θ r h k = observed Δ θ r h (λ e → k (fst e))
  experiment δ (right p) with experiment δ p
  ... | observed Δ θ r h k = observed Δ θ r h (λ e → k (snd e))
  experiment δ (supply {a} fo x p) with experiment (D.extend δ x) p
  ... | observed Δ θ r h k = observed Δ θ (λ v → r (L.vs v)) (λ v → h (L.vs v))
      (λ e → k (e x argument))
    where
    module G = M.Chart θ
    argument : G.G.P a x
    argument = subst (G.G.P a) (h L.vz) (G.reflect fo (L.head (r L.vz)))

  probe-square : ∀ {Γ a z} {t u : L.Term Γ a} (ctx : FirstContext Γ) (g : Data z)
    (p : Probe a z) (e : t L.≈ u) (γ : D.Env Γ) →
    Square (cong (read p) (D.sound e γ))
           (cong (λ n → read p (D.eval (L.embed n) γ)) (E.nf-invariant e))
           (cong (read p) (D.normalization t γ)) (cong (read p) (D.normalization u γ))
  probe-square {t = t} {u} ctx g p e γ = λ i j → fst (sq i j)
    where
    module X = Experiment (experiment γ p)
    module G = X.G.G
    η : G.Env⁺ γ
    η v = subst (G.P _) (X.tracks v) (X.G.reflect (ctx v) (L.head (X.locate v)))
    at : ∀ {b : L.Term _ _} → Σ[ x ∈ D.Val _ ] G.P _ x
    at {b} = read p (D.eval b γ) , X.probe⁺ (G.eval⁺ b η)
    path : ∀ {b c : L.Term _ _} (d : b L.≈ c) → at {b} ≡ at {c}
    path d i = read p (D.sound d γ i) , X.probe⁺ (G.sound⁺ d η i)
    sq = isSet→SquareP (λ _ _ → X.G.total-set g) (path e)
           (λ i → at {L.embed (E.nf-invariant e i)}) (path (N.normalizes t)) (path (N.normalizes u))

  -- Extensionality of products and functions reassembles each of the four
  -- boundary paths from its actual observable components.
  assemble : ∀ {a} {x y z w : D.Val a} {p : x ≡ y} {q : z ≡ w} {l : x ≡ z} {r : y ≡ w} →
    Observable a → (∀ {b} (g : Data b) (v : Probe a b) →
      Square (cong (read v) p) (cong (read v) q) (cong (read v) l) (cong (read v) r)) → Square p q l r
  assemble key² h = h keyᴰ stop
  assemble ticket² h = h ticketᴰ stop
  assemble (pair² a b) h i j = assemble a (λ g p → h g (left p)) i j ,
                                assemble b (λ g p → h g (right p)) i j
  assemble (fun² a b) h i j x = assemble b (λ g p → h g (supply a x p)) i j

  generated-square : ∀ {Γ a} {t u : L.Term Γ a} → FirstContext Γ → Observable a →
    (e : t L.≈ u) (γ : D.Env Γ) →
    Square (D.sound e γ) (cong (λ n → D.eval (L.embed n) γ) (E.nf-invariant e))
           (D.normalization t γ) (D.normalization u γ)
  generated-square ctx fo e γ = assemble fo (λ g p → probe-square ctx g p e γ)

  module Displayed {Γ a} (ctx : FirstContext Γ) (fo : Observable a)
      (Ω : Norm.I.Context Γ) (A : Norm.I.Family Ω a) where
    module V = Norm.At Ω A
    over-normal : (x y : V.Raw) (e : fst x L.≈ fst y) →
      V.Over x y e ≃ (V.normalize x ≡ V.normalize y)
    over-normal x y e = V.coherent-over x y e (λ γ → generated-square ctx fo e (Norm.I.env Ω γ))
