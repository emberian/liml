{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherArchiveQuantifiers where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat.Base using (ℕ)
import ConversionSyntaxHigherArchiveScanCanonical as Canonical
import ConversionSyntaxHigherGraft as Saved
import ReflectedRelationBase

Hom : ∀ {i p q} {I : Type i} → (I → Type p) → (I → Type q) → Type (ℓ-max i (ℓ-max p q))
Hom {I = I} P Q = (x : I) → P x → Q x

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  private module Ground = ReflectedRelationBase.Over Atom Edge using (Ground)
  module Models {m v} (G : Ground.Ground m) (H : Ground.Ground v) where
    module Old = Saved.Over.Models.Old Atom Edge G H using (Prompt; Snapshot; module Tree; Receipt; take; result; program)
    module New = Saved.Over.Models.New Atom Edge G H using (Prompt; Snapshot; Receipt; take; result; program)

    module Family (j : Old.Prompt) (k : New.Prompt) where
      private module Base = Saved.Over.Models.Family.Base Atom Edge G H j k using (Bridge; module Bridge)
      module Compared {e z} (bridge : Base.Bridge e) (V : ∀ {x y} →
          Base.Bridge.WorldR bridge x y → Old.result j x → New.result k y → Type z) where
        private module BR = Base.Bridge bridge using (CommandR)
        module Rel = Saved.Over.Models.Family.Compared.Rel Atom Edge G H j k bridge V using (ProgramR; AnswerLifts)
        module At {w} (d : Rel.ProgramR w (Old.program j) (New.program k)) (n : ℕ) where
          private module Cut = Saved.Over.Models.Family.Compared.At Atom Edge G H j k bridge V d n using (Graft)
          module With (offer : ∀ {x y s c t} (o : BR.CommandR {x} {y} s c t)
                    (ans : Old.Tree.Answer x c) → isContr (Rel.AnswerLifts o ans)) where
            private
              module Graph = Canonical.Over.Models.Family.Compared.At.With Atom Edge G H j k bridge V d n offer
                using (Inherited; canonical; dependent-every; promote)
            X = Old.Receipt j n
            Y = New.Receipt k n
            promote = Graph.promote

            -- Each point supplies the source and target snapshots, their
            -- machine comparison, and its square along both reload paths.
            Incidence : X → Y → Type _
            Incidence α β = Cut.Graft (Old.take j n α) (New.take k n β)
            Origins : Y → Type _
            Origins β = Σ[ α ∈ X ] Incidence α β
            carried : (α : X) → Incidence α (promote α)
            carried α = Graph.canonical α .snd .snd

            Some : ∀ {p} → (X → Type p) → Y → Type _
            Some P β = Σ[ o ∈ Origins β ] P (fst o)
            Every : ∀ {p} → (X → Type p) → Y → Type _
            Every P β = (o : Origins β) → P (fst o)
            Pull : ∀ {q} → (Y → Type q) → X → Type q
            Pull Q α = Q (promote α)

            some-map : ∀ {a b} {P : X → Type a} {Q : X → Type b} → Hom P Q → Hom (Some P) (Some Q)
            some-map u β (o , v) = o , u (fst o) v
            every-map : ∀ {a b} {P : X → Type a} {Q : X → Type b} → Hom P Q → Hom (Every P) (Every Q)
            every-map u β f o = u (fst o) (f o)

            module _ {p q} (P : X → Type p) (Q : Y → Type q) where
              private
                data-to-map : Hom (Some P) Q ≃
                  ((t : Graph.Inherited) → P (t .snd .fst) → Q (t .fst))
                data-to-map = isoToEquiv (iso (λ f t v → f (t .fst) (t .snd , v))
                  (λ f β u → f (β , fst u) (snd u)) (λ _ → refl) (λ _ → refl))

                map-to-method : Hom Q (Every P) ≃
                  ((t : Graph.Inherited) → Q (t .fst) → P (t .snd .fst))
                map-to-method = isoToEquiv (iso (λ f t v → f (t .fst) v (t .snd))
                  (λ f β v o → f (β , o) v) (λ _ → refl) (λ _ → refl))

              left-adjunction : Hom (Some P) Q ≃ Hom P (Pull Q)
              left-adjunction = data-to-map ∙ₑ Graph.dependent-every (λ t → P (t .snd .fst) → Q (t .fst))

              countranspose : Hom Q (Every P) ≃ Hom (Pull Q) P
              countranspose = map-to-method ∙ₑ Graph.dependent-every (λ t → Q (t .fst) → P (t .snd .fst))

              right-adjunction : Hom (Pull Q) P ≃ Hom Q (Every P)
              right-adjunction = invEquiv countranspose

            left-natural : ∀ {a b c h} {P : X → Type a} {P′ : X → Type b} {Q : Y → Type c} {Q′ : Y → Type h}
              (pre : Hom P′ P) (post : Hom Q Q′) (method : Hom (Some P) Q) →
              left-adjunction P′ Q′ .fst (λ β v → post β (method β (some-map pre β v))) ≡
              (λ α v → post (promote α) (left-adjunction P Q .fst method α (pre α v)))
            left-natural pre post method = refl

            right-natural : ∀ {a b c h} {P : X → Type a} {P′ : X → Type b} {Q : Y → Type c} {Q′ : Y → Type h}
              (pre : Hom Q′ Q) (post : Hom P P′) (method : Hom Q (Every P)) →
              countranspose P′ Q′ .fst (λ β v → every-map post β (method β (pre β v))) ≡
              (λ α v → post α (countranspose P Q .fst method α (pre (promote α) v)))
            right-natural pre post method = refl

            module OnMachines {p q} (P : Old.Snapshot j n → Type p) (Q : New.Snapshot k n → Type q) where
              OldEvidence : X → Type p
              OldEvidence α = P (Old.take j n α)
              NewEvidence : Y → Type q
              NewEvidence β = Q (New.take k n β)
              some = left-adjunction OldEvidence NewEvidence
              every = right-adjunction OldEvidence NewEvidence
