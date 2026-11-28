{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeMapCongruence where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as S
import GenerativeEnvironmentMap
import GenerativeWarrants

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  private module Env = GenerativeEnvironmentMap.Model Key Ticket Answers using (execute)
  private module W = GenerativeWarrants.Model Key Ticket Answers using (WEnv; evalW; module B; module D; module I)
  private module B = W.B using (sub-family)
  private module D = W.D using (Env; subEnv; eval)
  private module I = W.I using (syntax-map; on; tracks)

  Fixed : Type ℓ
  Fixed = ∀ {Γ a} {u : G.Tel Γ} {A : G.Ty Γ a} {t}
    (V : G.Valid u) (h k : G.Has u A t) (ρ : D.Env Γ) (η : W.WEnv u ρ) →
    W.evalW h ρ η ≡ W.evalW k ρ η

  module Compare {Γ Δ} (s : G.Tel Γ) (u : G.Tel Δ) (σ : L.Sub Γ Δ) (f : S.SubFit s u σ) where
    -- Only the receipts of the written entries of σ are ever compared.
    Slots : Type ℓ
    Slots = (g : S.SubFit s u σ) → ∀ {a} (v : L.Var Γ a) (δ : D.Env Δ) (η : W.WEnv u δ) →
      W.evalW (f v) δ η ≡ W.evalW (g v) δ η

    module With (agree : Slots) where
      private
        same : (g : S.SubFit s u σ) → Env.execute {s = s} {u} σ f ≡ Env.execute {s = s} {u} σ g
        same g i .I.syntax-map = σ
        same g i .I.on (δ , η) = D.subEnv σ δ , (λ v → transport
          (B.sub-family σ (G.lookup s v) δ (D.subEnv σ δ) (λ _ → refl) (D.eval (σ v) δ))
          (agree g v δ η i))
        same g i .I.tracks _ = refl

      along : (τ : L.Sub Γ Δ) (p : Path (L.Sub Γ Δ) σ τ) (g : S.SubFit s u τ) →
        Env.execute {s = s} {u} σ f ≡ Env.execute {s = s} {u} τ g
      along τ p = J (λ (τ : L.Sub Γ Δ) _ → (g : S.SubFit s u τ) →
        Env.execute {s = s} {u} σ f ≡ Env.execute {s = s} {u} τ g) same p

  module At (agree : Fixed) {Γ Δ} (s : G.Tel Γ) (u : G.Tel Δ) (V : G.Valid u) where
    module Run (σ : L.Sub Γ Δ) (f : S.SubFit s u σ) where
      -- A valid receiving telescope supplies the slot comparison for
      -- arbitrary expressions, including authored βη redexes.
      open Compare.With s u σ f (λ g v δ η → agree V (f v) (g v) δ η) public using (along)
