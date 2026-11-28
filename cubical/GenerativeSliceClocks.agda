{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSliceClocks where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; fiber; idEquiv)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Path using (PathP≃Path)
import GenerativeProjectionCharts as Charts
import GenerativeSliceWorlds as Worlds
import GenerativeSupportMask as Mask
import GenerativeSupportClosure as Closure
import GenerativeAnnotatedScope as C

private
  displayed : ∀ {ℓ l l′} {X : Type ℓ} {P : X → Type l} {Q : X → Type l′}
    (e : (x : X) → P x ≃ Q x) {x y : X} (p : x ≡ y) (u : P x) (v : P y) →
    PathP (λ i → P (p i)) u v ≃ PathP (λ i → Q (p i)) (fst (e x) u) (fst (e y) v)
  displayed {P = P} {Q} e {x} p u =
    J (λ y q → (v : P y) → PathP (λ i → P (q i)) u v ≃
      PathP (λ i → Q (q i)) (fst (e x) u) (fst (e y) v)) (λ v → congEquiv (e x)) p

-- The square retains both endpoint identifications. A full run whose
-- visible endpoints coincide can still fail to cover the specified path.
module Lifts {ℓ} {Full Visible : Type ℓ} (project : Full → Visible) (Repairs : Visible → Type ℓ)
  (extensions : (ξ : Visible) → fiber project ξ ≃ Repairs ξ) where

  Rail : ∀ {x y} → x ≡ y → fiber project x → fiber project y → Type _
  Rail p u v = Σ[ run ∈ fst u ≡ fst v ] PathP (λ i → project (run i) ≡ p i) (snd u) (snd v)

  paths : ∀ {x y} (p : x ≡ y) (u : fiber project x) (v : fiber project y) →
    Rail p u v ≃ PathP (λ i → Repairs (p i)) (fst (extensions x) u) (fst (extensions y) v)
  paths p u v = isoToEquiv (iso (λ rail i → fst rail i , snd rail i)
    (λ w → (λ i → fst (w i)) , (λ i → snd (w i))) (λ _ → refl) (λ _ → refl))
    ∙ₑ displayed extensions p u v

  -- A closed full history over a chosen visible loop is exactly a
  -- fixed-point witness of that loop on the full hidden repair, including
  -- its raw valuations, dependent evidence and coordinate tracks.
  fixed : ∀ {x} (clock : x ≡ x) (u : fiber project x) →
    Rail clock u u ≃ (subst Repairs clock (fst (extensions x) u) ≡ fst (extensions x) u)
  fixed clock u = paths clock u u ∙ₑ PathP≃Path _ _ _

module Model {ℓ} (K Ticket : Type ℓ) (Answers : K → Ticket → Type ℓ) where
  private module W = Worlds.Model K Ticket Answers using (module At)
  module At {Γ} (s : C.ScopeCode Γ) (m : Mask.Mask Γ) (h : Closure.Closed s m) where
    private module S = W.At s m h using (project; Repairs; world-extensions)
    open Lifts S.project S.Repairs S.world-extensions public

    -- Changing the chart preserves the exact repair-indexed queries.
    -- A second projection instead nests its choice of intermediate repair.
    module Reindex = Charts.Projection S.project S.Repairs S.world-extensions
      using (frobenius; module Change; module Then)
