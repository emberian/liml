{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxEditingSynthesis where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv using (_≃_; isEquiv; fiber)
open import ConversionSyntaxEditing using (Script)
import ConversionSyntaxEditing
import ConversionSyntaxEditingMerge
import ConversionSyntaxEditingPrograms
import ConversionSyntaxEditingRules

module At {ℓ} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  module E = ConversionSyntaxEditing.At X F gate
  module M = ConversionSyntaxEditingMerge.At X F gate
  module P = ConversionSyntaxEditingPrograms.At X F gate

  module Pair {G} {Γ : E.M.Con G} {x A} (s t : Script) where
    Source = E.M.Body Γ x A
    PairDoc = M.Meeting Γ x A s t
    Residual : PairDoc → Type (ℓ-suc ℓ)
    Residual m = E.Fill (M.unite m)

    -- The two readers inspect the source separately.
    read-both : Source → PairDoc
    read-both b = fst (E.cut s b) , fst (E.cut t b) , M.common s t b

    -- The editor emits ordinary instructions in the grammar of residuals.
    program : (m : PairDoc) → P.Edit (P.slots (M.unite m)) (P.source Γ x A)
    program m = P.compile (M.unite m)

    produce : ∀ m → Residual m → Source
    produce m u = P.run (program m) (fst (P.layout (M.unite m)) u)

    checks : ∀ m u → read-both (produce m u) ≡ m
    checks m u = cong read-both (P.rebuilds (M.unite m) u) ∙ M.replay (snd (snd m)) u

    -- This particular emitted program produces every source with both
    -- recorded documents and their specified match. Its input space also
    -- captures all higher identifications between possible reconstructions.
    exact : (m : PairDoc) → Residual m ≃ fiber read-both m
    exact m = (λ u → produce m u , checks m u) , Proof.exact m
      where
      emit : Σ PairDoc Residual ≃ Source
      emit = (λ p → produce (fst p) (snd p)) , subst isEquiv
        (funExt (λ { (m , u) → sym (P.rebuilds (M.unite m) u) })) (snd (M.complete s t))
      module Proof = ConversionSyntaxEditingRules.Exact Residual emit read-both (λ { (m , u) → checks m u })
