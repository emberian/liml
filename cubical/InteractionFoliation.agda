{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionFoliation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEquiv; _∙ₑ_; fiber; isEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Empty.Base using (⊥; rec)
open import Cubical.Data.Sum using (_⊎_; inl; inr; Π⊎≃)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop; Σ-cong-equiv-fst; fiberProjEquiv)
open import Cubical.Relation.Nullary using (yes; no; isProp¬)
import InteractionFoliationClock as Clock
import InteractionFoliationParser as Parser
import InteractionFoliationRecovery as Recovery
import ResidentProtocol as RP

-- Refine an old clock by admitting edits at any microscopic prefix.
-- Saved fencepost values may themselves be dependent programs or paths.
-- Every newly editable interior owes exactly the value of the chosen
-- policy there, including all higher structure of its possible choices.
module Edits {ℓ} (S : RP.Signature ℓ ℓ ℓ) where
  module L = Clock.At S
  module With (C : L.Shot → Type ℓ) where
    module W = L.With C
    module By (decide : (x : L.Shot) → C x → (a : L.Event x) → W.P.Program C (L.step x a)) where
      module A = W.By decide
      module P = Parser.At.With.By S C decide

      module At (z : A.Position) where
        Fine = L.Prefix (fst z)
        Grouped = A.Blocks z
        include : Grouped → Fine
        include = A.upstream

        Interior = Σ[ h ∈ Fine ] (fiber include h → ⊥)

        join : Grouped ⊎ Interior → Fine
        join (inl b) = include b
        join (inr (h , _)) = h

        private
          split : Fine → Grouped ⊎ Interior
          split h with P.lift? z h
          ... | yes (b , _) = inl b
          ... | no inside = inr (h , inside)

          restore : ∀ h → join (split h) ≡ h
          restore h with P.lift? z h
          ... | yes (b , fits) = fits
          ... | no _ = refl

          recover : ∀ k → split (join k) ≡ k
          recover (inl b) with P.lift? z (include b)
          ... | yes lifted = cong inl (cong fst (P.unique-lift z (include b) lifted (b , refl)))
          ... | no missing = rec (missing (b , refl))
          recover (inr (h , inside)) with P.lift? z h
          ... | yes lifted = rec (inside lifted)
          ... | no _ = cong inr (Σ≡Prop (λ y → isProp¬ (fiber include y)) refl)

        partition : Grouped ⊎ Interior ≃ Fine
        partition = isoToEquiv (iso join split restore recover)

        -- Each newly admitted checkpoint carries an executable clock
        -- continuation, at the same native cut where the edit is supplied.
        pending : (h : Interior) → W.P.Program C (L.reopen (fst h))
        pending (h , _) = P.reopen-clock z h

        module Policy {p} (V : Fine → Type p) where
          Old = (k : Grouped) → V (include k)
          Fresh = (new : Interior) → V (fst new)
          All = (h : Fine) → V h

          restrict : All → Old
          restrict s k = s (include k)

          private
            split-policy : All ≃ (Old × Fresh)
            split-policy =
              ((λ s k → s (join k)) , Recovery.Universal.exact-pull join (snd partition) V) ∙ₑ Π⊎≃

          extensions : (saved : Old) → fiber restrict saved ≃ Fresh
          extensions saved =
            Σ-cong-equiv-fst {B = λ z → fst z ≡ saved} split-policy
            ∙ₑ invEquiv (fiberProjEquiv Old (λ _ → Fresh) saved)
