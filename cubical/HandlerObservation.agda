{-# OPTIONS --cubical --safe --guardedness #-}
module HandlerObservation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
import Cubical.HITs.PropositionalTruncation as Tr
import ResidentProtocol as RP
import ResidentHandler as RH
import HandlerReconstruction as HR

-- Run the *same* adaptive source protocol in unrelated recipient
-- environments. Each has its own command alphabet, clocks and private state.
-- A predicate is allowed to observe the whole source history, including
-- paths between its replies, without inspecting either private handler.
module Compare {w c r v₀ d₀ u₀ v₁ d₁ u₁ e₀ e₁ : Level}
  (S : RP.Signature w c r) (T₀ : RP.Signature v₀ d₀ u₀) (T₁ : RP.Signature v₁ d₁ u₁)
  (H : RH.Between.Handler S T₀ e₀) (K : RH.Between.Handler S T₁ e₁) where
  private
    module L = RP.Protocol S
    module O = RP.Protocol T₀
    module N = RP.Protocol T₁
    module HO = RH.Between.Using S T₀ H
    module HN = RH.Between.Using S T₁ K
    module PO = HR.Between S T₀ H
    module PN = HR.Between S T₁ K

  module At {a x y z} {A : L.World → Type a} (p : L.Program A x)
            (old : HO.State x y) (current : HN.State x z) where
    Archive = L.Play p
    Prior = PO.Repairs p old
    Now = PN.Repairs p current

    OldBox : ∀ {b} → (Archive → Type b) → Type _
    OldBox Q = O.Box (HO.run p old) (λ γ → Q (PO.decode p old γ))

    NewBox : ∀ {b} → (Archive → Type b) → Type _
    NewBox Q = N.Box (HN.run p current) (λ γ → Q (PN.decode p current γ))

    -- A proof-relevant translator must be able to recover actual old
    -- implementations for each current one. Testing the translator on
    -- the family of old implementations itself extracts this map.
    Recover = (ρ : Archive) → Now ρ → Prior ρ

    transfer : Recover → ∀ {b} (Q : Archive → Type b) → OldBox Q → NewBox Q
    transfer recover Q q = invEq (PN.Claims.necessary p current Q)
      (λ ρ n → PO.Claims.necessary p old Q .fst q ρ (recover ρ n))

    extract : ((Q : Archive → Type (ℓ-max r u₀)) → OldBox Q → NewBox Q) → Recover
    extract f = PN.Claims.necessary p current Prior .fst
      (f Prior (invEq (PO.Claims.necessary p old Prior) (λ _ o → o)))

    -- For propositions, only the existence of each implementation is
    -- observable. It suffices for the receiver's supported histories to
    -- be included in the sender's, without a choice of old evidence.
    OldSupport : Archive → Type (ℓ-max r u₀)
    OldSupport = λ ρ → Tr.∥ Prior ρ ∥₁
    NewSupport : Archive → Type (ℓ-max r u₁)
    NewSupport = λ ρ → Tr.∥ Now ρ ∥₁
    Covered = (ρ : Archive) → NewSupport ρ → OldSupport ρ
    Preserves = (Q : Archive → Type (ℓ-max r u₀)) → ((ρ : Archive) → isProp (Q ρ)) →
                OldBox Q → NewBox Q

    transfer-fact : Covered → ∀ {b} (Q : Archive → Type b) → ((ρ : Archive) → isProp (Q ρ)) →
                    OldBox Q → NewBox Q
    transfer-fact cov Q prop q = invEq (PN.Claims.necessary p current Q) λ ρ n →
      Tr.rec (prop ρ) (PO.Claims.necessary p old Q .fst q ρ) (cov ρ Tr.∣ n ∣₁)

    support-test : Preserves → Covered
    support-test f ρ = Tr.rec Tr.squash₁
      (PN.Claims.necessary p current OldSupport .fst
        (f OldSupport (λ _ → Tr.squash₁) (invEq (PO.Claims.necessary p old OldSupport)
          (λ _ o → Tr.∣ o ∣₁))) ρ)

    all-facts : Preserves ≃ Covered
    all-facts = isoToEquiv (iso support-test (λ cov → transfer-fact cov)
      (λ _ → isPropΠ (λ _ → isPropΠ (λ _ → Tr.squash₁)) _ _)
      (λ _ → isPropΠ (λ Q → isPropΠ (λ prop → isPropΠ
        (λ _ → isPropΠ (λ γ → prop (PN.decode p current γ))))) _ _))

    -- The very same inclusion characterizes the opposite direction for
    -- existential observations. A may-test can single out one history
    -- up to a path. The outcome of the test is mere existence.
    OldMay : ∀ {b} → (Archive → Type b) → Type _
    OldMay Q = Tr.∥ O.Diamond (HO.run p old) (λ γ → Q (PO.decode p old γ)) ∥₁

    NewMay : ∀ {b} → (Archive → Type b) → Type _
    NewMay Q = Tr.∥ N.Diamond (HN.run p current) (λ γ → Q (PN.decode p current γ)) ∥₁

    Reflects = (Q : Archive → Type r) → NewMay Q → OldMay Q

    reflect-witness : Covered → ∀ {b} (Q : Archive → Type b) → NewMay Q → OldMay Q
    reflect-witness cov Q = Tr.rec Tr.squash₁ λ { (γ , q) →
      let ρ = PN.decode p current γ
          n = PN.exact p current ρ .fst (γ , refl)
      in Tr.map (λ o → invEq (PO.Claims.possible p old Q) (ρ , o , q)) (cov ρ Tr.∣ n ∣₁) }

    singleton-test : Reflects → Covered
    singleton-test reflect ρ = Tr.rec Tr.squash₁ λ n →
      Tr.map (PO.exact p old ρ .fst)
        (reflect (λ σ → σ ≡ ρ) Tr.∣ invEq (PN.exact p current ρ) n ∣₁)

    all-possibilities : Reflects ≃ Covered
    all-possibilities = isoToEquiv (iso singleton-test (λ cov → reflect-witness cov)
      (λ _ → isPropΠ (λ _ → isPropΠ (λ _ → Tr.squash₁)) _ _)
      (λ _ → isPropΠ (λ _ → isPropΠ (λ _ → Tr.squash₁)) _ _))
