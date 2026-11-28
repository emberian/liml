{-# OPTIONS --cubical --safe --guardedness #-}
module EffectTransformerLogic where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.HITs.PropositionalTruncation as Tr using (∥_∥₁; ∣_∣₁; isPropPropTrunc)
open import Cubical.Data.Empty.Base using (⊥)
import EffectTransformers as ET
import EffectTransformersPrograms
import ResidentProtocol as RP

-- Which old run obligations can be inferred after applying a program edit?
-- The proof-relevant and merely logical questions have different answers.
module Along {l r : Level} {Old : Type l} {New : Type r} (origin : New → Old) where
  h = ℓ-max l r
  Case = Old → Type h

  Box : Case → Type h
  Box Q = (u : Old) → Q u
  Box′ : Case → Type h
  Box′ Q = (v : New) → Q (origin v)
  Diamond : Case → Type h
  Diamond Q = Σ Old Q
  Diamond′ : Case → Type h
  Diamond′ Q = Σ[ v ∈ New ] Q (origin v)

  pull : (Q : Case) → Box Q → Box′ Q
  pull Q g v = g (origin v)
  project : (Q : Case) → Diamond′ Q → Diamond Q
  project Q (v , p) = origin v , p

  Cover = (u : Old) → fiber origin u
  Surjective = (u : Old) → ∥ fiber origin u ∥₁

  -- A uniform way to realize every old `may` witness, or recover every
  -- old `must` evidence, includes a choice of new run above each old run.
  reflect-box : Cover → (Q : Case) → Box′ Q → Box Q
  reflect-box choose Q proof u = subst Q (choose u .snd) (proof (choose u .fst))

  box-requires-section : ((Q : Case) → Box′ Q → Box Q) → Cover
  box-requires-section reflect = reflect (fiber origin) (λ v → v , refl)

  retain-diamond : Cover → (Q : Case) → Diamond Q → Diamond′ Q
  retain-diamond choose Q (u , p) = choose u .fst , subst Q (sym (choose u .snd)) p

  diamond-requires-section : ((Q : Case) → Diamond Q → Diamond′ Q) → Cover
  diamond-requires-section retain u =
    fst chosen , lower (snd chosen)
    where chosen = retain (λ u′ → Lift {j = r} (u′ ≡ u)) (u , lift refl)

  -- Asking whether a proposition holds, or merely whether a successful
  -- play exists, only requires mere coverage. No choice axiom is used.
  reflect-truth : Surjective → (Q : Case) → ((u : Old) → isProp (Q u)) → Box′ Q → Box Q
  reflect-truth cover Q unique proof u = Tr.rec (unique u)
    (λ { (v , path) → subst Q path (proof v) }) (cover u)

  truth-requires-coverage : ((Q : Case) → ((u : Old) → isProp (Q u)) → Box′ Q → Box Q) → Surjective
  truth-requires-coverage reflect = reflect (λ u → ∥ fiber origin u ∥₁)
                                     (λ _ → isPropPropTrunc) (λ v → ∣ v , refl ∣₁)

  retain-possibility : Surjective → (Q : Case) → ∥ Diamond Q ∥₁ → ∥ Diamond′ Q ∥₁
  retain-possibility cover Q = Tr.rec isPropPropTrunc λ { (u , p) →
    Tr.map (λ { (v , path) → v , subst Q (sym path) p }) (cover u) }

  possibility-requires-coverage : ((Q : Case) → ∥ Diamond Q ∥₁ → ∥ Diamond′ Q ∥₁) → Surjective
  possibility-requires-coverage retain u =
    Tr.map (λ { (v , p) → v , lower p })
        (retain (λ u′ → Lift {j = r} (u′ ≡ u)) ∣ u , lift refl ∣₁)

  -- A hole in coverage has a canonical separating postcondition.
  -- The old execution supplies its identity path. Every purported new
  -- witness would choose an actual run in the empty origin fiber.
  module Missing (u : Old) (missing : fiber origin u → ⊥) where
    separated : Diamond (λ v → Lift {j = r} (v ≡ u))
    separated = u , lift refl
    excludes : Diamond′ (λ v → Lift {j = r} (v ≡ u)) → ⊥
    excludes (v , p) = missing (v , lower p)

module Program {w c r v d e k} (S : RP.Signature w c r) (T : RP.Signature v d e)
               (W : Type k) (from : RP.Signature.World S → W) (to : RP.Signature.World T → W)
               (x : RP.Signature.World S) (y : RP.Signature.World T) where
  module H = EffectTransformersPrograms.Clock S T W from to x y
  module Source = ET.At H.source

  -- The origin map comes from the transformer itself, recovered by running
  -- it once per shape at the universal indexed family of named receipts.
  module For (h : Level) (op : H.Probe.ProgramMap h) (s : Source.Shape) =
    Along (λ v′ → fst (snd (H.Probe.read h op s) v′))
