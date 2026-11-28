{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedGlobularTerms where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; _∙ₑ_)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
import GlobularObservation as G
import ReflectedCalculus as Core
import ReflectedTermIdentity

module For {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  private module I = ReflectedTermIdentity.Identity Atom Edge
  module L = Core.Syntax Atom Edge using (Con; Ty; Tm; Sub; idT; codeT; box; splice; pull)

  -- Every globular comparison of object-language terms has an actual
  -- type and an actual term in the lower object language. Boundaries
  -- need not be loops and need not be reflexive at any level.
  module Present {z} (T : Type z) (Γ : L.Con) (a : L.Ty Γ) (handle : T → L.Tm Γ a) where
    mutual
      form : (n : ℕ) → G.Boundary n T → L.Ty Γ
      form zero _ = a
      form (suc n) (b , u , v) = L.idT (form n b) (write n b u) (write n b v)

      write : (n : ℕ) (b : G.Boundary n T) → G.Cell n T b → L.Tm Γ (form n b)
      write zero _ t = handle t
      write (suc n) (b , u , v) h =
        I.internal {Γ} {form n b} {write n b u} {write n b v} (cong (write n b) h)

    archive : ∀ {Δ} (n : ℕ) (b : G.Boundary n T) → G.Cell n T b → L.Tm Δ (L.codeT Γ (form n b))
    archive n b h = L.box Γ (write n b h)

    open-at : ∀ {Δ} (σ : L.Sub Δ Γ) (n : ℕ) (b : G.Boundary n T) →
      G.Cell n T b → L.Tm Δ (L.pull (form n b) σ)
    open-at σ n b h = L.splice (archive n b h) σ

  module At (Γ : L.Con) (a : L.Ty Γ) = Present (L.Tm Γ a) Γ a (λ t → t)

  module Read {m} (K : Type m) (Reply : K → Type m) (gate : K → K → K)
    (atom : Atom → K) (edge : ∀ a b → Edge a b → atom a ≡ atom b) where
    module M = Core.Syntax.Model Atom Edge K Reply gate atom edge using (Env; El; val; env)
    private module Id = I.Read K Reply gate atom edge

    module Sector {z} (T : Type z) (Γ : L.Con) (a : L.Ty Γ) (γ : M.Env Γ)
      (handle : T → L.Tm Γ a) (value : T → M.El a γ) (at-value : (t : T) → M.val (handle t) γ ≡ value t) where
      open Present T Γ a handle

      mutual
        meaning : (n : ℕ) (b : G.Boundary n T) →
          M.El (form n b) γ ≃ G.Cell n (M.El a γ) (G.image n value b)
        meaning zero _ = idEquiv _
        meaning (suc n) (b , u , v) = congEquiv
          {x = M.val (write n b u) γ} {y = M.val (write n b v) γ} (meaning n b)
          ∙ₑ pathToEquiv (λ i → exact n b u i ≡ exact n b v i)

        exact : (n : ℕ) (b : G.Boundary n T) (h : G.Cell n T b) →
          fst (meaning n b) (M.val (write n b h) γ) ≡ G.act n value b h
        exact zero _ t = at-value t
        exact (suc n) (b , u , v) h =
          cong (fst (meaning (suc n) (b , u , v)))
            (Id.exact {Γ} {form n b} {write n b u} {write n b v} (cong (write n b) h) γ)
          ∙ fromPathP {A = λ i → exact n b u i ≡ exact n b v i}
                      (λ i j → exact n b (h j) i)

    module Cut (Γ : L.Con) (a : L.Ty Γ) (γ : M.Env Γ) =
      Sector (L.Tm Γ a) Γ a γ (λ t → t) (λ t → M.val t γ) (λ _ → refl)

    -- The archived proof can be opened at a different context along any
    -- object-language substitution. Its full meaning is then computed
    -- at the environment reconstructed by that particular substitution.
    replay : ∀ {Γ Δ} (a : L.Ty Γ) (σ : L.Sub Δ Γ) (δ : M.Env Δ)
      (n : ℕ) (b : G.Boundary n (L.Tm Γ a)) (h : G.Cell n (L.Tm Γ a) b) →
      fst (Cut.meaning Γ a (M.env σ δ) n b) (M.val (At.open-at Γ a σ n b h) δ)
        ≡ G.act n (λ t → M.val t (M.env σ δ)) b h
    replay {Γ} a σ δ n b h = Cut.exact Γ a (M.env σ δ) n b h

    -- If the source can name every value at this cut, it can name every
    -- semantic higher proof over those names, at arbitrary dimension.
    -- The hypothesis asks for an actual quotation of values and its
    -- evaluation law. Arbitrary external environments need not supply it.
    module Quoted (Γ : L.Con) (a : L.Ty Γ) (γ : M.Env Γ)
      (quote-value : M.El a γ → L.Tm Γ a)
      (at-value : (x : M.El a γ) → M.val (quote-value x) γ ≡ x) where
      X = M.El a γ
      module Q = Present X Γ a quote-value
      private module S = Sector X Γ a γ quote-value (λ x → x) at-value

      decode : (n : ℕ) (b : G.Boundary n X) → M.El (Q.form n b) γ ≃ G.Cell n X b
      decode n b = S.meaning n b ∙ₑ pathToEquiv (λ i → G.Cell n X (G.id-boundary n b i))

      quotes : (n : ℕ) (b : G.Boundary n X) (h : G.Cell n X b) →
        fst (decode n b) (M.val (Q.write n b h) γ) ≡ h
      quotes n b h = cong (transport (λ i → G.Cell n X (G.id-boundary n b i))) (S.exact n b h)
                   ∙ fromPathP (G.id-cell n b h)
