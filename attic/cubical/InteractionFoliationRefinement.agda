{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionFoliationRefinement where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; fiber; isEquiv; isPropIsEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Functions.Embedding using (isEmbedding; isPropIsEmbedding)
open import Cubical.Functions.Image using (Image; restrictToImage; isEquivEmbeddingOntoImage; isEmbeddingFromIsEquivToImage)
import InteractionFoliationRecovery as Recovery

-- Add exactly one requested observation to the format. It may be a
-- program or a dependent (cut, resident) with nontrivial higher paths.
module Preserve {h b a} {H : Type h} {B : Type b} (q : H → B)
    (A : B → Type a) (saved : (x : H) → A (q x)) where
  Report = Σ B A
  report : H → Report
  report x = q x , saved x

  -- The remaining indistinguishable origins agree both on the old report
  -- and, over *the very same path*, on the preserved observation.
  Origins : (r : B) → A r → Type _
  Origins r v = Σ[ o ∈ fiber q r ] PathP (λ i → A (o .snd i)) (saved (o .fst)) v

  origins : ∀ r v → fiber report (r , v) ≃ Origins r v
  origins r v = isoToEquiv (iso
    (λ { (x , path) → (x , cong fst path) , (λ i → snd (path i)) })
    (λ { ((x , base) , above) → x , λ i → base i , above i })
    (λ _ → refl) (λ _ → refl))

  -- Give any alternative enrichment its own evidence type at each report.
  -- A decoder preserving the chosen checkpoint is exactly a translation
  -- from that alternative to this report which retains the base by
  -- construction and commutes with the actual fine-history encodings.
  module Alternative {d} (D : B → Type d) (send : (x : H) → D (q x)) where
    Source = Σ B D
    alt : H → Source
    alt x = q x , send x

    Readers = (r : B) → D r → A r
    evaluate : Readers → (x : H) → A (q x)
    evaluate read x = read (q x) (send x)

    Over : Type _
    Over = (entry : Source) → A (fst entry)

    translate : Over → Source → Report
    translate over entry = fst entry , over entry

    -- Agreement lies over refl at the retained base. An unconstrained
    -- path of reports could silently use a base automorphism instead.
    Format = Σ[ over ∈ Over ] ((x : H) → snd (translate over (alt x)) ≡ saved x)

    minimum : fiber evaluate saved ≃ Format
    minimum = isoToEquiv (iso
      (λ { (read , law) → (λ z → read (fst z) (snd z)) , funExt⁻ law })
      (λ { (over , agrees) → (λ r d → over (r , d)) , funExt agrees })
      (λ _ → refl) (λ _ → refl))

-- Some consumers only open reports actually emitted by this version. The
-- evidence of reachability is *mere* so it cannot reveal the fine history.
module Emitted {ℓ} {H B : Type ℓ} (q : H → B) where
  module Seen = Recovery.Universal (restrictToImage q)

  -- On the emitted image the universal criterion weakens from equivalence
  -- to embedding. Empty fibers are harmless, multiple or higher origins
  -- in a nonempty fiber are still observable by a suitable dependent edit.
  emitted-complete : Seen.All ≃ isEmbedding q
  emitted-complete = Seen.all-complete ∙ₑ isoToEquiv (iso
    (isEmbeddingFromIsEquivToImage q)
    (λ emb → isEquivEmbeddingOntoImage (q , emb))
    (λ _ → isPropIsEmbedding _ _)
    (λ _ → isPropIsEquiv (restrictToImage q) _ _))
