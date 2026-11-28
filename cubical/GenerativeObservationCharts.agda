{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeObservationCharts where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; equivEq; idEquiv; invEquiv; invEq; retEq; isPropIsEquiv; _∙ₑ_; equivΠCod)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Path using (compPathlEquiv; compPathrEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ≡PropEquiv)
open import Cubical.Data.Bool using (Bool; false; true; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (Unit; Unit*; tt; tt*)
import GenerativeObservationDispatch
import TwoPort as Ports

-- A responding fiber may itself depend on the cut. At an arbitrary
-- clock the grant is exactly a higher square between the input action
-- and the answer action, evaluated at every possible original witness.
module Moving {ℓ ℓ′ ℓ″} {X : Type ℓ} (F : X → Type ℓ′) (G : X → Type ℓ″) where
  Chart : X → Type (ℓ-max ℓ′ ℓ″)
  Chart k = F k ≃ G k

  Commutes : {k j : X} (p : k ≡ j) → Chart k → Chart j → Type (ℓ-max ℓ′ ℓ″)
  Commutes {k} p c d = (x : F k) → subst G p (c .fst x) ≡ d .fst (subst F p x)

  exact : {k j : X} (p : k ≡ j) (c : Chart k) (d : Chart j) →
    PathP (λ i → Chart (p i)) c d ≃ Commutes p c d
  exact {k} p c = J motive base p
    where
    motive : (j : X) → k ≡ j → Type (ℓ-max ℓ′ ℓ″)
    motive j r = (d : Chart j) → PathP (λ i → Chart (r i)) c d ≃ Commutes r c d
    base : motive k refl
    base d = invEquiv (Σ≡PropEquiv isPropIsEquiv) ∙ₑ
      isoToEquiv (iso funExt⁻ funExt (λ _ → refl) (λ _ → refl)) ∙ₑ
      equivΠCod (λ x → compPathlEquiv (substRefl {B = G} (c .fst x)) ∙ₑ
        compPathrEquiv (cong (d .fst) (sym (substRefl {B = F} x))))

-- A specific installed labeling is a capability that permits an
-- observable answer. The action of a clock on that capability is forced
-- by how the clock acts on the whole fiber of possible inputs.
module Labeling {ℓ ℓ′ ℓ″} {X : Type ℓ} (F : X → Type ℓ′) (Y : Type ℓ″) where
  Chart : X → Type (ℓ-max ℓ′ ℓ″)
  Chart k = F k ≃ Y

  unchanged-answer : {k j : X} (p : k ≡ j) {c : Chart k} {d : Chart j}
    (q : PathP (λ i → Chart (p i)) c d) (x : F k) →
    c .fst x ≡ d .fst (subst F p x)
  unchanged-answer p q x i = q i .fst (subst-filler F p x i)

  -- A chart can return to itself precisely when the clock acts
  -- pointwise as the identity. The forward direction uses injectivity;
  -- the reverse constructs the path of installed equivalences.
  fixed-inputs : {k : X} (p : k ≡ k) (c : Chart k) →
    PathP (λ i → Chart (p i)) c c → (x : F k) → subst F p x ≡ x
  fixed-inputs p c q x = sym (retEq c (subst F p x))
    ∙ cong (invEq c) (sym (unchanged-answer p q x)) ∙ retEq c x

  renew : {k : X} (p : k ≡ k) (c : Chart k) →
    ((x : F k) → subst F p x ≡ x) → PathP (λ i → Chart (p i)) c c
  renew p c fixed = toPathP (equivEq (funExt (λ x →
    cong (fresh .fst) (sym (fixed x)) ∙ sym (unchanged-answer p (subst-filler Chart p c) x))))
    where fresh = subst Chart p c

  -- A line of chart equivalences is a pointwise comparison at the
  -- transported argument. Path induction reduces the line of domains
  -- to ordinary function extensionality, retaining higher repairs.
  chart-lines : {k j : X} (p : k ≡ j) (c : Chart k) (d : Chart j) →
    PathP (λ i → Chart (p i)) c d ≃ ((x : F k) → c .fst x ≡ d .fst (subst F p x))
  chart-lines p c d = Moving.exact F (λ _ → Y) p c d ∙ₑ equivΠCod (λ x →
    compPathlEquiv (sym (transportRefl (c .fst x))))

  exact : {k : X} (p : k ≡ k) (c : Chart k) →
    PathP (λ i → Chart (p i)) c c ≃ ((x : F k) → subst F p x ≡ x)
  exact p c = chart-lines p c c ∙ₑ equivΠCod (λ x →
    invEquiv (congEquiv c) ∙ₑ isoToEquiv (iso sym sym (λ _ → refl) (λ _ → refl)))

module Port where
  module L = Labeling Ports.Address Bool
  module M = GenerativeObservationDispatch.Model Unit Ports.TwoPort (Unit* {ℓ-suc ℓ-zero})
    (λ k _ → Lift {j = ℓ-suc ℓ-zero} (Ports.Address k))

  -- Authorization contains a labeling of the subject's fiber, not just
  -- a flag at the receiving vat. A read at another cut must transport
  -- this very capability or furnish another labeling there.
  table : M.Installation
  M.Installation.CanRead table _ _ k _ _ = Lift (L.Chart k)
  M.Installation.observe table _ _ _ _ h c = lower c .fst (lower h)

  standard = idEquiv Bool
  new-chart = subst L.Chart Ports.swap standard

  read : L.Chart Ports.standard → Bool → Bool
  read c b = M.Installation.observe table Ports.standard tt Ports.standard tt* (lift b) (lift c)

  reads-bit : (b : Bool) → read standard b ≡ b
  reads-bit _ = refl

  reads-renamed : (b : Bool) → b ≡ read new-chart (subst Ports.Address Ports.swap b)
  reads-renamed = L.unchanged-answer Ports.swap (subst-filler L.Chart Ports.swap standard)

  -- A receiver requesting the very same labeling after the swap has
  -- an impossible obligation. Carrying the transported labeling works,
  -- and what used to be local false is now physically read at true.
  no-same-permit : PathP (λ i → L.Chart (Ports.swap i)) standard standard → ⊥
  no-same-permit old = false≢true (sym (L.fixed-inputs Ports.swap standard old false) ∙ Ports.port₀)

  new-label : read new-chart true ≡ false
  new-label = sym (reads-renamed false ∙ cong (read new-chart) Ports.port₀)

  permits-differ : new-chart ≡ standard → ⊥
  permits-differ same = no-same-permit (toPathP same)
