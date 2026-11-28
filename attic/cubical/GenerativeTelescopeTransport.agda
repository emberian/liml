{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeTelescopeTransport where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
import GenerativeTelescope as G
import GenerativeTelescopeContext as C
import GenerativeEmbedding
import DependentInterface
import GenerativeConversionCoherence
import GenerativeCutPath
import SemanticCutAction

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module Cut = GenerativeCutPath.Model K T Answers using (cut-path; composition-square)
  module Action = SemanticCutAction.Model K T
  private module H = GenerativeConversionCoherence.Model K T Answers using (agrees; unit)
  private module B = GenerativeEmbedding.Model K T Answers using (worlds)
  private module I = DependentInterface.Model K T using (Map; identity; compose; extend; env)
  open Cut public using (cut-path; composition-square)
  open Action public using (along; along-id; along-compose; move; move-compose; move-route)

  cut-agrees : ∀ {Γ} {s u : G.Tel Γ} (p q : s C.≋ u) → cut-path p ≡ cut-path q
  cut-agrees C.same-root C.same-root = refl
  cut-agrees (C.same-snoc p e) (C.same-snoc q f) j i = I.extend (cut-agrees p q j i)
    (λ ω v → H.agrees e f (I.env (cut-agrees p q j i) ω) v j i)

  cut-id : ∀ {Γ} (s : G.Tel Γ) → cut-path (C.ctx-refl s) ≡ refl
  cut-id G.root = refl
  cut-id (G.snoc s A) j i = I.extend (cut-id s j i)
    (λ ω v → H.unit A (I.env (cut-id s j i) ω) v j i)

  cut-loop : ∀ {Γ} {s : G.Tel Γ} (p : s C.≋ s) → cut-path p ≡ refl
  cut-loop {s = s} p = cut-agrees p (C.ctx-refl s) ∙ cut-id s

  recut : ∀ {Γ} {s u : G.Tel Γ} → s C.≋ u → I.Map (B.worlds s) (B.worlds u)
  recut p = along (cut-path p)

  recut-compose : ∀ {Γ} {s u z : G.Tel Γ} (p : s C.≋ u) (q : u C.≋ z) →
    recut (C.ctx-trans p q) ≡ I.compose (recut p) (recut q)
  recut-compose p q = Action.along-triangle (cut-path p) (cut-path q) (cut-path (C.ctx-trans p q))
    (composition-square p q)

  recut-loop : ∀ {Γ} {s : G.Tel Γ} (p : s C.≋ s) → recut p ≡ I.identity
  recut-loop {s = s} p = cong along (cut-loop p) ∙ along-id (B.worlds s)

  -- A program or a host may already have supplied an arbitrary tracked
  -- map. Rewriting the declarations at either end carries its full space
  -- of possible realizations and comparisons to the rewritten telescopes.
  rechart : ∀ {Γ Δ} {s s′ : G.Tel Γ} {u u′ : G.Tel Δ} → s C.≋ s′ → u C.≋ u′ →
    I.Map (B.worlds s) (B.worlds u) ≃ I.Map (B.worlds s′) (B.worlds u′)
  rechart p q = move (cut-path p) (cut-path q)

  comparisons : ∀ {Γ Δ} {s s′ : G.Tel Γ} {u u′ : G.Tel Δ}
    (p : s C.≋ s′) (q : u C.≋ u′) (f g : I.Map (B.worlds s) (B.worlds u)) →
    (f ≡ g) ≃ (fst (rechart p q) f ≡ fst (rechart p q) g)
  comparisons p q f g = congEquiv (rechart p q)

  rechart-compose : ∀ {Γ Δ Ξ} {s s′ : G.Tel Γ} {u u′ : G.Tel Δ} {v v′ : G.Tel Ξ}
    (p : s C.≋ s′) (q : u C.≋ u′) (r : v C.≋ v′)
    (f : I.Map (B.worlds s) (B.worlds u)) (g : I.Map (B.worlds u) (B.worlds v)) →
    fst (rechart p r) (I.compose f g) ≡ I.compose (fst (rechart p q) f) (fst (rechart q r) g)
  rechart-compose p q r = move-compose (cut-path p) (cut-path q) (cut-path r)
